module
public import OpenTuring.Calculus.CGB2.Proof.Elimination
public import OpenTuring.Calculus.SevenHead.Generic.RestrictedImplication
@[expose] public section

namespace OpenTuring.Calculus.CGB2.Proof
open OpenTuring.FirstOrder
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model

structure SwProofRules {A : Type*} [L_arith.Structure A] (P : A → Prop) : Prop where
  zero : P (zeroA A)
  a16 : ∀ a d h, P (cAxA16SwA A a d h)
  a5 : ∀ a d h, P (cAxA5'SwA A a d h)
  a2 : ∀ d h, P (cAxA2SwA A d h)
  a7 : ∀ a d h u, leA A u d → P (cAxA7SwA A a d h u)
  gate : ∀ a d h, a ≠ d → a ≠ h → P (cAxGSwA A a d h)
  mp : ∀ {a b}, P (cISwA A a b) → P a → P b
  gen : ∀ x {p}, P p → P (cQSwA A x p)

variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA) {P : A → Prop}
include hPA

/-- The order restriction in AX is eliminated propositionally before swapping
codes; swapping itself does not preserve the arithmetic order. -/
theorem SwProofRules.a7_all (rules : SwProofRules P) (a d h u : A) :
    P (cAxA7SwA A a d h u) := by
  let implication : OpenTuring.Calculus.SevenHead.RestrictedImplication.Rules
      (cISwA A) (leA A) (fun p => PLift (P p)) := {
    mp := fun p q => ⟨rules.mp p.down q.down⟩
    row := fun d h a u below => ⟨rules.a7 a d h u below⟩
    refl := pa_le_refl hPA
    boundLeft := fun b below => pa_le_trans hPA below (pa_left_le_cISw hPA _ b)
    boundRight := fun a below => pa_le_trans hPA below (pa_right_le_cISw hPA a _) }
  exact (OpenTuring.Calculus.SevenHead.RestrictedImplication.rho8All implication d h a u).down

theorem cProof_eliminate_sw (defined : FiniteDefinable L_arith A (fun arguments : Fin 1 → A => (P) (arguments 0))) (rules : SwProofRules P)
    {p : A} (proof : CProofA A p) : P (swA A hPA p) := by
  apply cProof_eliminate hPA (P := fun x => P (swA A hPA x))
    (defined.comp (f := fun xs => swA A hPA (xs 0)) (pa_definableFun1_swA hPA)) _ proof
  exact {
    zero := by simpa only [pa_swA_zero hPA] using rules.zero
    a16 := fun a d h => by simpa only [pa_swA_cAxA16A hPA] using rules.a16 (swA A hPA a) (swA A hPA d) (swA A hPA h)
    a5 := fun a d h => by simpa only [pa_swA_cAxA5'A hPA] using rules.a5 (swA A hPA a) (swA A hPA d) (swA A hPA h)
    a2 := fun d h => by simpa only [pa_swA_cAxA2A hPA] using rules.a2 (swA A hPA d) (swA A hPA h)
    a7 := fun a d h u _ => by simpa only [pa_swA_cAxA7A hPA] using rules.a7_all hPA (swA A hPA a) (swA A hPA d) (swA A hPA h) (swA A hPA u)
    gate := fun a d h ad ah => by
      simpa only [pa_swA_cAxGA hPA] using rules.gate (swA A hPA a) (swA A hPA d) (swA A hPA h)
        (fun same => ad (pa_swA_inj hPA same)) (fun same => ah (pa_swA_inj hPA same))
    mp := fun first second => rules.mp (by simpa only [pa_swA_cIA hPA] using first) second
    gen := fun x _ previous => by simpa only [pa_swA_cQA hPA] using rules.gen (swA A hPA x) previous }

end OpenTuring.Calculus.CGB2.Proof
