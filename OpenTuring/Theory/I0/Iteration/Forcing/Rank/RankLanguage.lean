module
public import OpenTuring.SetTheory.Forcing.Extension
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.RankTables

@[expose] public section

open OpenTuring.OmegaInterpretation
namespace OpenTuring.SetTheory.Forcing.RankForcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open InverseReflection (edgeDef edge_defines ball_bound bex_bound imp_bound edge_bounded)
open OpenTuring.FirstOrder.MembershipFragment (Formula)

def slots {n : Nat} (i j : Fin n) : Fin 7 → SetTheorySemiterm Empty (n + 5) :=
  ![#0,#1,#2,#3,#4,#(i.succ.succ.succ.succ.succ),#(j.succ.succ.succ.succ.succ)]

/-- Forcing for formulas over the evaluations of names in a specified
transitive ground set S. P bounds the atomic comparison certificates.
All quantifiers of the translation are bounded by ground sets. -/
def translate : {n : Nat} → Formula n → SetTheorySemisentence (n + 5)
  | _, .eq i j => (Rew.embSubsts (slots i j)) ▹ equalDef
  | _, .mem i j => (Rew.embSubsts (slots i j)) ▹ memberDef
  | _, .bot => ⊥
  | _, .imp a b =>
    let u := translate a
    let v := translate b
    “S P Q ord p. ∀ q ∈ Q, !edgeDef ord q p → !u S P Q ord q ⋯ → !v S P Q ord q ⋯”
  | _, .ex a =>
    let u := translate a
    “S P Q ord p. ∀ q ∈ Q, !edgeDef ord q p → ∃ r ∈ Q, !edgeDef ord r q ∧ ∃ x ∈ S, !u S P Q ord r x ⋯”

theorem translate_bounded {n : Nat} (φ : Formula n) : ℬ[∈, ℒₛₑₜ].Closure (translate φ) := by
  induction φ with
  | eq => exact equal_bounded.rew _
  | mem => exact member_bounded.rew _
  | bot => exact .falsum _
  | imp a b ha hb =>
    unfold translate
    apply ball_bound
    exact imp_bound (edge_bounded.rew _) (imp_bound (ha.rew _) (hb.rew _))
  | ex a ha =>
    unfold translate
    apply ball_bound
    apply imp_bound (edge_bounded.rew _)
    apply bex_bound
    apply Bounding.Closure.and (edge_bounded.rew _)
    exact bex_bound _ (ha.rew _)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def Holds (S Q order p : V) {n : Nat} (φ : Formula n) (v : Fin n → V) : Prop :=
  (translate φ).Evalb (S :> certificatePool S Q :> Q :> order :> p :> v)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem atom_eval {n : Nat} (atom : SetTheorySemisentence 7) (S P Q order p : V)
    (v : Fin n → V) (i j : Fin n) :
    ((Rew.embSubsts (slots i j)) ▹ atom).Evalb (S :> P :> Q :> order :> p :> v) ↔
      atom.Evalb ![S,P,Q,order,p,v i,v j] := by
  rw [Semiformula.Evalb.eq_1,Semiformula.eval_embSubsts]
  have args : Semiterm.val (S :> P :> Q :> order :> p :> v) Empty.elim ∘ slots i j = ![S,P,Q,order,p,v i,v j] := by
    funext k
    fin_cases k <;> rfl
  rw [args]

theorem holds_eq {S Q order p : V} (tr : IsTransitive S) {n : Nat} (v : Fin n → V) (hv : ∀ i, v i ∈ S) (i j : Fin n) :
    Holds S Q order p (.eq i j) v ↔ ForcesEqual Q order p (v i) (v j) :=
  (atom_eval equalDef _ _ _ _ _ v i j).trans (equal_eval tr (hv _) (hv _))

theorem holds_mem {S Q order p : V} (tr : IsTransitive S) {n : Nat} (v : Fin n → V) (hv : ∀ i, v i ∈ S) (i j : Fin n) :
    Holds S Q order p (.mem i j) v ↔ ForcesMember Q order p (v i) (v j) :=
  (atom_eval memberDef _ _ _ _ _ v i j).trans (member_eval tr (hv _) (hv _))

theorem holds_imp {S Q order p : V} {n : Nat} (a b : Formula n) (v : Fin n → V) :
    Holds S Q order p (.imp a b) v ↔ ∀ q ∈ Q, Refines order q p →
      Holds S Q order q a v → Holds S Q order q b v := by
  simp [Holds,translate,edge_defines.iff,Refines,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

theorem holds_ex {S Q order p : V} {n : Nat} (a : Formula (n+1)) (v : Fin n → V) :
    Holds S Q order p (.ex a) v ↔ ∀ q ∈ Q, Refines order q p →
      ∃ r ∈ Q, Refines order r q ∧ ∃ x ∈ S, Holds S Q order r a (x :> v) := by
  simp [Holds,translate,edge_defines.iff,Refines,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

theorem holds_mono {S Q order p q : V} (tr : IsTransitive S)
    (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
    {n : Nat} (φ : Formula n) (v : Fin n → V) (hv : ∀ i, v i ∈ S) (hp : p ∈ Q) (hq : q ∈ Q) (le : Refines order q p) :
    Holds S Q order p φ v → Holds S Q order q φ v := by
  intro h
  cases φ with
  | eq i j => exact (holds_eq tr v hv i j).mpr (force_equal_mono trans hq le ((holds_eq tr v hv i j).mp h))
  | mem i j => exact (holds_mem tr v hv i j).mpr (force_member_mono trans hq le ((holds_mem tr v hv i j).mp h))
  | bot => exact h
  | imp a b => exact (holds_imp a b v).mpr fun r hr rq => (holds_imp a b v).mp h r hr (trans r hr q hq p hp rq le)
  | ex a => exact (holds_ex a v).mpr fun r hr rq => (holds_ex a v).mp h r hr (trans r hr q hq p hp rq le)

theorem holds_def (S Q order : V) {n : Nat} (φ : Formula n) (v : Fin n → V) :
    ℒₛₑₜ-predicate[V] (fun p => Holds S Q order p φ v) := by
  let args : Fin (n+5) → SetTheorySemiterm V 1 := &S :> &(certificatePool S Q) :> &Q :> &order :> #0 :> fun i => &(v i)
  refine ⟨(Rew.embSubsts args) ▹ translate φ,fun e => ?_⟩
  rw [Semiformula.eval_embSubsts]
  have env : Semiterm.val e id ∘ args = S :> certificatePool S Q :> Q :> order :> e 0 :> v := by
    simp only [args,Matrix.comp_vecCons'']
    rfl
  rw [env]
  rfl

theorem witness_def (S Q order : V) {n : Nat} (φ : Formula (n+1)) (v : Fin n → V) :
    ℒₛₑₜ-predicate[V] (fun p => ∃ x ∈ S, Holds S Q order p φ (x :> v)) := by
  let args : Fin ((n+1)+5) → SetTheorySemiterm V 2 := &S :> &(certificatePool S Q) :> &Q :> &order :> #1 :> #0 :> fun i => &(v i)
  have inside : (ℒₛₑₜ).Definable (fun e : Fin 2 → V => e 0 ∈ S) :=
    DefinableRel.comp (P := Membership.mem) (DefinableFunction.const S) (DefinableFunction.projection 0)
  apply Definable.exs (R := fun e x => x ∈ S ∧ Holds S Q order (e 0) φ (x :> v))
  apply inside.and
  refine ⟨(Rew.embSubsts args) ▹ translate φ,fun e => ?_⟩
  rw [Semiformula.eval_embSubsts]
  have env : Semiterm.val e id ∘ args = S :> certificatePool S Q :> Q :> order :> e 1 :> e 0 :> v := by
    simp only [args,Matrix.comp_vecCons'']
    rfl
  rw [env]
  rfl

end OpenTuring.SetTheory.Forcing.RankForcing
