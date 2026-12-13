module
public import OpenTuring.Arithmetic.Interpretation.Closing
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.DerivabilityCondition.D1

/-! Marker syntax and proof transport independent of the chosen target theory. -/
@[expose] public section
namespace OpenTuring.Arithmetic.Interpretation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {Target : Language} (ι : Interp Target)

/-- The sentence asserting that the interpretation's marked domain is inhabited. -/
def markerSentence : Sentence Target := ∃¹ ι.mark

variable [Target.Encodable] [Target.LORDefinable]
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

lemma markAt_bvar : markAt ι (^#0 : V) = ⌜ι.mark⌝ := by
  have h1 : IsSemiformula Target 1 (tq ι.mark : V) := by simpa using tq_semiformula (V := V) ι.mark
  have hw : IsSemitermVec Target 1 1 (^#0 ∷ (0 : V)) := by
    rw [show (1 : V) = 0 + 1 by simp]; simp
  have e : subst Target (^#0 ∷ (0 : V)) (tq ι.mark : V) = (tq ι.mark : V) :=
    subst_eq_self h1 hw (fun i hi => by
      rcases (lt_one_iff_eq_zero.mp hi) with rfl; simp)
  unfold markAt
  rw [e]; exact tq_eq _


variable {U : Theory Target} [U.Δ₁]

/-- Internalize a proof that a marker has a witness in the target theory. -/
theorem marker_sequent (proof : U ⊢ ∃¹ ι.mark) :
    Derivable U (insert (^∃ (markAt ι (^#0 : V))) (0 : V)) := by
  have h := internal_provable_iff_internal_derivable.mp
    (tprovable_iff_provable.mp (internal_provable_of_outer_provable (V := V) proof))
  simpa [markAt_bvar,Sentence.quote_def,emptyset_def,tmpl_val,tq_eq] using h

end OpenTuring.Arithmetic.Interpretation
