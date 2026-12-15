module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.WindowTruth
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.ClauseBounds

/-! Atomic readback at fixed indices of a proper six-stage window. The
local equations have no homogeneity premise. A common bounded truth
predicate then transfers those equations to the numerical clauses. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Supported.Tower OpenTuring.SetTheory.Recursion
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open OpenTuring.Encoding.Pairing.Square
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} {ladder : ClosedLadder order} {top : Ordinal V}
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation
variable {placement : V} {base : arithmeticTranslation.Model V}

theorem Window.member_atom (window : Window top placement base) (first second : N) (index : Fin 5) :
    InternalAtoms.truth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement (Tags.evenCode first second).val (position base index.val).val ↔
    evalAt ladder top placement base first index.val ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (evalAt ladder top placement base second (index.val+1)) (level placement base index.val) := by
  have shifted : NaturalOffsets.shift 1 (position base index.val).val = (position base (index.val+1)).val :=
    NaturalOffsets.shift_fixed_of_int base index.val (index.val+1) 1 (by omega)
  rw [InternalAtoms.truth_member,shifted]
  exact (and_iff_right (window.inside index.val (by omega))).trans
    (and_iff_right (window.inside (index.val+1) (by omega)))

theorem Window.equal_atom (window : Window top placement base) (first second : N) (index : Fin 6) :
    InternalAtoms.truth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement (Tags.oddCode first second).val (position base index.val).val ↔
    evalAt ladder top placement base first index.val = evalAt ladder top placement base second index.val := by
  rw [InternalAtoms.truth_equal]
  exact and_iff_right (window.inside index.val (by omega))

theorem Window.common_member (window : Window top placement base)
    {cutoff lower upper : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff lower upper truth)
    (first second : N) (bounded : Tags.evenCode first second < cutoff) (index : Fin 5)
    (after : lower ≤ position base index.val) (before : position base index.val ≤ upper) :
    truth (Tags.evenCode first second) ↔
    evalAt ladder top placement base first index.val ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (evalAt ladder top placement base second (index.val+1)) (level placement base index.val) :=
  (common bounded after before).trans (window.member_atom first second index)

theorem Window.common_equal (window : Window top placement base)
    {cutoff lower upper : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff lower upper truth)
    (first second : N) (bounded : Tags.oddCode first second < cutoff) (index : Fin 6)
    (after : lower ≤ position base index.val) (before : position base index.val ≤ upper) :
    truth (Tags.oddCode first second) ↔
      evalAt ladder top placement base first index.val = evalAt ladder top placement base second index.val :=
  (common bounded after before).trans (window.equal_atom first second index)

theorem Window.member_at (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (first second : N) (bounded : Tags.evenCode first second < cutoff) (index : Fin 5) :
    truth (Tags.evenCode first second) ↔
    evalAt ladder top placement base first index.val ∈ objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
      (evalAt ladder top placement base second (index.val+1)) (level placement base index.val) :=
  window.common_member common first second bounded index (by simp [position])
    (NaturalWindows.add_on_left (Nat.cast_le.mpr (show index.val ≤ 5 from by omega)) base)

theorem Window.equal_at (window : Window top placement base)
    {cutoff : N} {truth : N → Prop}
    (common : WindowTruth (SupportedAlgebra.algebra ladder top) (SupportedAlgebra.membership ladder top)
      placement cutoff base (position base 5) truth)
    (first second : N) (bounded : Tags.oddCode first second < cutoff) (index : Fin 6) :
    truth (Tags.oddCode first second) ↔
      evalAt ladder top placement base first index.val = evalAt ladder top placement base second index.val :=
  window.common_equal common first second bounded index (by simp [position])
    (NaturalWindows.add_on_left (Nat.cast_le.mpr (show index.val ≤ 5 from by omega)) base)

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
