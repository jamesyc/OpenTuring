module
public import OpenTuring.SetTheory.Coding.SetAssignments
public import OpenTuring.SetTheory.Forcing.QuotientModel
public import Init.Data.Fin.Lemmas
public import Mathlib.Tactic.FinCases

public section

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.Forcing
open OpenTuring.SetTheory
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.SetAssignments (at_defines at_iff_mem_kpair)
open OpenTuring.SetTheory.Graphs (atDef)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A condition forces a statement densely below itself. This presentation
is definable in the ground and can be tested by all generics through p. -/
@[expose] def ForcesBelow (Q order p : V) {n : Nat} (φ : Formula n) (env : Fin n → V) : Prop :=
  ∀ r ∈ Q, Refines order r p → ∃ t ∈ Q, Refines order t r ∧ nameLanguage.Forces Q order t φ env

def forcesBelowDef {n : Nat} (φ : Formula n) : SetTheorySemisentence (n + 3) :=
  let form := nameLanguage.translate φ
  “Q o p. ∀ r ∈ Q, !atDef o r p → ∃ t ∈ Q, !atDef o t r ∧ !form Q o t ⋯”

theorem forcesBelow_eval {n : Nat} (φ : Formula n) (Q order p : V) (env : Fin n → V) :
    (forcesBelowDef φ).Evalb (Q :> order :> p :> env) ↔ ForcesBelow Q order p φ env := by
  simp [forcesBelowDef,ForcesBelow,AtomicLanguage.Forces,Refines,at_defines.iff,at_iff_mem_kpair,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

theorem forcesBelow_defines {n : Nat} (φ : Formula n) : Defined (fun v : Fin (n+3) → V => ForcesBelow (v 0) (v 1) (v 2) φ (fun i => v i.succ.succ.succ)) (forcesBelowDef φ) := by
  refine .mk fun v => ?_
  have e : v 0 :> v 1 :> v 2 :> (fun i : Fin n => v i.succ.succ.succ) = v := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> rfl
  exact e ▸ forcesBelow_eval φ (v 0) (v 1) (v 2) (fun i => v i.succ.succ.succ)

theorem forcesBelow_pair_defines (φ : Formula 2) :
    Defined (fun v : Fin 5 → V => ForcesBelow (v 0) (v 1) (v 2) φ ![v 3,v 4]) (forcesBelowDef φ) := by
  refine .mk fun v => ?_
  have eq : (fun i : Fin 2 => v i.succ.succ.succ) = ![v 3,v 4] := by funext i; fin_cases i <;> rfl
  exact eq ▸ (forcesBelow_defines (V := V) φ).iff v

theorem definable_forcesBelow {n k : Nat} (φ : Formula n) (Q order : V)
    (p : (Fin k → V) → V) (params : Fin n → (Fin k → V) → V)
    (dp : (ℒₛₑₜ).DefinableFunction p) (ds : ∀ i, (ℒₛₑₜ).DefinableFunction (params i)) :
    (ℒₛₑₜ).Definable (fun e : Fin k → V => ForcesBelow Q order (p e) φ (fun i => params i e)) := by
  let slots := (fun _ : Fin k → V => Q) :> (fun _ => order) :> p :> params
  have defined : ∀ i, (ℒₛₑₜ).DefinableFunction (slots i) :=
    Fin.cases (DefinableFunction.const Q) (Fin.cases (DefinableFunction.const order) (Fin.cases dp ds))
  exact Definable.substitution (forcesBelow_defines (V := V) φ).to_definable (f := slots) defined

theorem definable_below_pair {k : Nat} (φ : Formula 2) (Q order : V)
    (p x y : (Fin k → V) → V) (dp : (ℒₛₑₜ).DefinableFunction p)
    (dx : (ℒₛₑₜ).DefinableFunction x) (dy : (ℒₛₑₜ).DefinableFunction y) :
    (ℒₛₑₜ).Definable (fun e : Fin k → V => ForcesBelow Q order (p e) φ ![x e,y e]) := by
  let d := definable_forcesBelow φ Q order p ![x,y] dp (Fin.cases dx (Fin.cases dy fun i => i.elim0))
  apply d.of_iff
  intro e
  have same : (fun i : Fin 2 => ![x,y] i e) = ![x e,y e] := by funext i; fin_cases i <;> rfl
  rw [same]

variable {Q order : V}
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
variable (refl : ∀ p ∈ Q, Refines order p p)

theorem below_iff_every_generic [Countable V] {p : V} (hp : p ∈ Q) {n : Nat} (φ : Formula n) (env : Fin n → V) :
    ForcesBelow Q order p φ env ↔ ∀ H : GroundGeneric Q (Refines order), H.holds p →
      φ.eval (quotientMembership trans H refl) (Quotient.mk (nameSetoid trans H refl) ∘ env) := by
  constructor
  · intro dense H hpH
    have defR : ℒₛₑₜ-relation[V] (Refines order) := by unfold Refines; definability
    obtain ⟨q,hq,forced⟩ := H.meets_below defR refl _ (forces_def nameLanguage φ env Q order) hpH dense trans
    exact (name_quotient_truth trans H refl φ env).mpr ⟨q,hq,forced⟩
  · intro all s hs sp
    obtain ⟨H,gs⟩ := ground_generic_exists hs refl trans
    obtain ⟨q,hq,forced⟩ := (name_quotient_truth trans H refl φ env).mp (all H (H.weakens gs hp sp))
    obtain ⟨t,ht,ts,tq⟩ := H.directed gs hq
    exact ⟨t,H.condition _ ht,ts,nameLanguage.monotone trans (name_language_monotone trans) φ env
      (H.condition q hq) (H.condition t ht) tq forced⟩

theorem generic_below_truth [Countable V] (H : GroundGeneric Q (Refines order))
    {n : Nat} (φ : Formula n) (env : Fin n → V) :
    φ.eval (quotientMembership trans H refl) (Quotient.mk (nameSetoid trans H refl) ∘ env) ↔
      ∃ p, H.holds p ∧ ForcesBelow Q order p φ env := by
  constructor
  · intro h
    obtain ⟨p,hp,forced⟩ := (name_quotient_truth trans H refl φ env).mp h
    exact ⟨p,hp,fun r hr rp => ⟨r,hr,refl _ hr,nameLanguage.monotone trans (name_language_monotone trans)
      φ env (H.condition _ hp) hr rp forced⟩⟩
  · rintro ⟨p,hp,forced⟩
    exact (below_iff_every_generic trans refl (H.condition _ hp) φ env).mp forced H hp

end OpenTuring.SetTheory.Forcing
