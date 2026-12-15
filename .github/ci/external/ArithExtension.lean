module
import FutureConsumer.Literal
import OpenTuring.Logic.AxiomSet
import OpenTuring.Arithmetic.Model.BinaryHistory.Bounded
import OpenTuring.Arithmetic.Model.PA.Axioms

set_option warningAsError true

namespace FutureConsumer
open OpenTuring.Logic (AxiomSet)
open OpenTuring.Arithmetic.Model OpenTuring.Arithmetic.Model.BinaryHistory
open _root_.FirstOrder _root_.FirstOrder.Language

-- The caller selects the extension. It is not a parameter of the replay code.
private def target (extra : L_arith.Sentence) : L_arith.Theory :=
  {p | AxiomSet.adjoin (· ∈ PA) extra p}

theorem target_iff {A : Type} [L_arith.Structure A] (extra : L_arith.Sentence) :
    A ⊨ target extra ↔ A ⊨ PA ∧ A ⊨ extra := by
  change A ⊨ (PA ∪ {extra}) ↔ _
  simp only [Theory.model_union_iff, Theory.model_singleton_iff]

theorem read_in_PA_extension {A : Type} [L_arith.Structure A] (extra : L_arith.Sentence)
    (h : A ⊨ target extra) :
    (A ⊨ haltsWithin literal 3) ∧ ¬ (A ⊨ haltsWithin literal 2) := by
  have pa := ((target_iff extra).mp h).1
  exact ⟨(haltsWithin_iff pa literal 3).mpr ⟨3, le_rfl, nativeStops⟩,
    fun tooSoon => beforeStop ((haltsWithin_iff pa literal 2).mp tooSoon)⟩

end FutureConsumer
