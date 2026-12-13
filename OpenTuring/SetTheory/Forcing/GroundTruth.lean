module
public import OpenTuring.SetTheory.Forcing.GroundGeneric
public import OpenTuring.FirstOrder.MembershipFragment
public import OpenTuring.SetTheory.Graphs.FoundationSyntax
import Mathlib.Tactic.FinCases

public section
namespace OpenTuring.SetTheory.Forcing

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Graphs (atDef at_defines)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Atomic forcing formulas take the condition set, its order,
a condition, and two names, in that order. -/
structure AtomicLanguage where
  eqn : SetTheorySemisentence 5
  mem : SetTheorySemisentence 5

private def atomSlots {n : Nat} (i j : Fin n) : Fin 5 → SetTheorySemiterm Empty (n + 3) :=
  ![#0,#1,#2,#(i.succ.succ.succ),#(j.succ.succ.succ)]

def AtomicLanguage.translate (L : AtomicLanguage) : {n : Nat} → Formula n → SetTheorySemisentence (n + 3)
  | _,.eq i j => (Rew.embSubsts (atomSlots i j)) ▹ L.eqn
  | _,.mem i j => (Rew.embSubsts (atomSlots i j)) ▹ L.mem
  | _,.bot => ⊥
  | _,.imp a b =>
    let u := L.translate a
    let v := L.translate b
    “Q order p. ∀ q ∈ Q, !atDef order q p → !u Q order q ⋯ → !v Q order q ⋯”
  | _,.ex a =>
    let u := L.translate a
    “Q order p. ∀ q ∈ Q, !atDef order q p → ∃ r ∈ Q, !atDef order r q ∧ ∃ x, !u Q order r x ⋯”

@[expose] def AtomicLanguage.Forces (L : AtomicLanguage) (Q order p : V) {n : Nat} (φ : Formula n) (v : Fin n → V) :=
  (L.translate φ).Evalb (Q :> order :> p :> v)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem atom_eval {n : Nat} (A : SetTheorySemisentence 5) (Q order p : V) (v : Fin n → V) (i j : Fin n) :
    ((Rew.embSubsts (atomSlots i j)) ▹ A).Evalb (Q :> order :> p :> v) ↔ A.Evalb ![Q,order,p,v i,v j] := by
  rw [Semiformula.Evalb.eq_1,Semiformula.eval_embSubsts]
  have args : Semiterm.val (Q :> order :> p :> v) Empty.elim ∘ atomSlots i j = ![Q,order,p,v i,v j] := by
    funext k; fin_cases k <;> rfl
  rw [args]

private theorem imp_forces (L : AtomicLanguage) {n : Nat} (a b : Formula n) (v : Fin n → V) (Q order p : V) :
    L.Forces Q order p (.imp a b) v ↔ ∀ q ∈ Q, (⟨q,p⟩ₖ : V) ∈ order →
      L.Forces Q order q a v → L.Forces Q order q b v := by
  simp [AtomicLanguage.Forces,AtomicLanguage.translate,at_defines.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

private theorem ex_forces (L : AtomicLanguage) {n : Nat} (a : Formula (n+1)) (v : Fin n → V) (Q order p : V) :
    L.Forces Q order p (.ex a) v ↔ ∀ q ∈ Q, (⟨q,p⟩ₖ : V) ∈ order →
      ∃ r ∈ Q, (⟨r,q⟩ₖ : V) ∈ order ∧ ∃ x, L.Forces Q order r a (x :> v) := by
  simp [AtomicLanguage.Forces,AtomicLanguage.translate,at_defines.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem forces_def (L : AtomicLanguage) {n : Nat} (φ : Formula n) (v : Fin n → V) (Q order : V) :
    ℒₛₑₜ-predicate[V] (fun p => L.Forces Q order p φ v) := by
  let args : Fin (n+3) → SetTheorySemiterm V 1 := &Q :> &order :> #0 :> fun i => &(v i)
  refine ⟨(Rew.embSubsts args) ▹ L.translate φ,fun e => ?_⟩
  rw [Semiformula.eval_embSubsts]
  have env : Semiterm.val e id ∘ args = Q :> order :> e 0 :> v := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> rfl
  rw [env]
  rfl

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem witnesses_def (L : AtomicLanguage) {n : Nat} (φ : Formula (n+1)) (v : Fin n → V) (Q order : V) :
    ℒₛₑₜ-predicate[V] (fun p => ∃ x, L.Forces Q order p φ (x :> v)) := by
  let args : Fin ((n+1)+3) → SetTheorySemiterm V 2 := &Q :> &order :> #1 :> #0 :> fun i => &(v i)
  apply Definable.exs (R := fun e x => L.Forces Q order (e 0) φ (x :> v))
  refine ⟨(Rew.embSubsts args) ▹ L.translate φ,fun e => ?_⟩
  rw [Semiformula.eval_embSubsts]
  have env : Semiterm.val e id ∘ args = Q :> order :> e 1 :> e 0 :> v := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases with
        | zero => rfl
        | succ i => cases i using Fin.cases <;> rfl
  rw [env]
  rfl

section Truth

variable {Q order : V} (L : AtomicLanguage)
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, (⟨a,b⟩ₖ : V) ∈ order → (⟨b,c⟩ₖ : V) ∈ order → (⟨a,c⟩ₖ : V) ∈ order)
variable (atomMono : ∀ A ∈ ([L.eqn,L.mem] : List _), ∀ p ∈ Q, ∀ q ∈ Q, (⟨q,p⟩ₖ : V) ∈ order → ∀ x y,
  A.Evalb ![Q,order,p,x,y] → A.Evalb ![Q,order,q,x,y])

include trans atomMono in
theorem AtomicLanguage.monotone {n : Nat} (φ : Formula n) (v : Fin n → V) {p q : V}
    (hp : p ∈ Q) (hq : q ∈ Q) (qp : (⟨q,p⟩ₖ : V) ∈ order) (h : L.Forces Q order p φ v) : L.Forces Q order q φ v := by
  cases φ with
  | eq i j =>
    exact (atom_eval L.eqn Q order q v i j).mpr
      (atomMono L.eqn (by simp) p hp q hq qp _ _ ((atom_eval L.eqn Q order p v i j).mp h))
  | mem i j =>
    exact (atom_eval L.mem Q order q v i j).mpr
      (atomMono L.mem (by simp) p hp q hq qp _ _ ((atom_eval L.mem Q order p v i j).mp h))
  | bot => exact h
  | imp a b =>
    exact (imp_forces L a b v Q order q).mpr fun r hr rq =>
      (imp_forces L a b v Q order p).mp h r hr (trans r hr q hq p hp rq qp)
  | ex a =>
    exact (ex_forces L a v Q order q).mpr fun r hr rq =>
      (ex_forces L a v Q order p).mp h r hr (trans r hr q hq p hp rq qp)

variable (G : GroundGeneric Q (fun p q : V => (⟨p,q⟩ₖ : V) ∈ order)) (refl : ∀ p ∈ Q, (⟨p,p⟩ₖ : V) ∈ order)
variable {M : Type} (E : M → M → Prop) (val : V → M) (onto : Function.Surjective val)
variable (eqTruth : ∀ a b, val a = val b ↔ ∃ p, G.holds p ∧ L.eqn.Evalb ![Q,order,p,a,b])
variable (memTruth : ∀ a b, E (val a) (val b) ↔ ∃ p, G.holds p ∧ L.mem.Evalb ![Q,order,p,a,b])

include trans atomMono refl onto eqTruth memTruth in
/-- Truth for ordinary first-order formulas in the quotient of the ground
names. Every dense decision used here is a set in the ground model. -/
theorem GroundGeneric.truth {n : Nat} (φ : Formula n) (v : Fin n → V) :
    φ.eval E (val ∘ v) ↔ ∃ p, G.holds p ∧ L.Forces Q order p φ v := by
  have defR : ℒₛₑₜ-relation[V] (fun p q : V => (⟨p,q⟩ₖ : V) ∈ order) := by definability
  induction φ with
  | eq i j =>
    exact (eqTruth (v i) (v j)).trans (exists_congr fun p => and_congr_right fun _ => (atom_eval L.eqn Q order p v i j).symm)
  | mem i j =>
    exact (memTruth (v i) (v j)).trans (exists_congr fun p => and_congr_right fun _ => (atom_eval L.mem Q order p v i j).symm)
  | bot =>
    simp [Formula.eval,AtomicLanguage.Forces,AtomicLanguage.translate]
  | imp a b left right =>
    constructor
    · intro implication
      by_cases yes : a.eval E (val ∘ v)
      · obtain ⟨p,hp,forced⟩ := (right v).mp (implication yes)
        exact ⟨p,hp,(imp_forces L a b v Q order p).mpr fun q hq qp _ =>
          L.monotone trans atomMono b v (G.condition p hp) hq qp forced⟩
      · obtain ⟨p,hp,decision⟩ := G.decides defR refl _ (forces_def L a v Q order)
        rcases decision with positive | negative
        · exact (yes ((left v).mpr ⟨p,hp,positive⟩)).elim
        · exact ⟨p,hp,(imp_forces L a b v Q order p).mpr fun q hq qp forced => (negative q hq qp forced).elim⟩
    · rintro ⟨p,hp,impl⟩
      intro holds
      obtain ⟨q,hq,forced⟩ := (left v).mp holds
      obtain ⟨r,hr,rp,rq⟩ := G.directed hp hq
      exact (right v).mpr ⟨r,hr,(imp_forces L a b v Q order p).mp impl r (G.condition _ hr) rp
        (L.monotone trans atomMono a v (G.condition _ hq) (G.condition _ hr) rq forced)⟩
  | ex a ih =>
    have env (x : V) : val ∘ (x :> v) = Fin.cases (val x) (val ∘ v) := by
      funext i
      cases i using Fin.cases <;> rfl
    constructor
    · rintro ⟨x,holds⟩
      obtain ⟨y,rfl⟩ := onto x
      obtain ⟨p,hp,forced⟩ := (ih (y :> v)).mp ((env y).symm ▸ holds)
      exact ⟨p,hp,(ex_forces L a v Q order p).mpr fun q hq qp => ⟨q,hq,refl q hq,y,
        L.monotone trans atomMono a (y :> v) (G.condition _ hp) hq qp forced⟩⟩
    · rintro ⟨p,hp,forced⟩
      obtain ⟨q,hq,y,truth⟩ := G.meets_below defR refl _ (witnesses_def L a v Q order) hp
        ((ex_forces L a v Q order p).mp forced) trans
      exact ⟨val y, env y ▸ (ih (y :> v)).mpr ⟨q,hq,truth⟩⟩

end Truth
end OpenTuring.SetTheory.Forcing
