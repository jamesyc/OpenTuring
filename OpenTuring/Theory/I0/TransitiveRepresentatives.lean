module
public import OpenTuring.Theory.I0.UltrapowerSemantics
public import OpenTuring.SetTheory.Classes.TransitiveClassStages

/-! The same constructible functions represent the ultrapower in a transitive ZF
class with all ordinals. Their equality and membership tests are absolute. -/
public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Coding.FormulaWords
open OpenTuring.SetTheory.Classes (TransitiveClass)

namespace OpenTuring.Theory.I0
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "Point" => Subtype P

private def memberPoint (a : Point) (x : V) (hx : x ∈ a.val) : Point :=
  ⟨x, TransitiveClass.mem a.property hx⟩

/-- The equality of represented values is absolute. A witness value is
a member of one of the supplied function ranges. -/
theorem class_codeEqual_iff (U f g : Point) :
    CodeEqual U f g ↔ CodeEqual U.val f.val g.val := by
  rw [codeEqual_read, codeEqual_read]
  constructor
  · rintro ⟨A, hA, equal⟩
    refine ⟨A.val, hA, fun t ht => ?_⟩
    let p := memberPoint A t ht
    obtain ⟨y, left, right⟩ := equal p ht
    exact ⟨y.val, (TransitiveClass.entry_iff f p y).mp left, (TransitiveClass.entry_iff g p y).mp right⟩
  · rintro ⟨A, hA, equal⟩
    refine ⟨memberPoint U A hA, hA, fun t ht => ?_⟩
    obtain ⟨y, left, right⟩ := equal t.val ht
    let q : Point := ⟨y, (TransitiveClass.pair_components f left).2⟩
    exact ⟨q, (TransitiveClass.entry_iff f t q).mpr left, (TransitiveClass.entry_iff g t q).mpr right⟩

/-- The membership relation on represented values is also absolute
between transitive models containing the measure and both graphs. -/
theorem class_codeMember_iff (U f g : Point) :
    CodeMember U f g ↔ CodeMember U.val f.val g.val := by
  rw [codeMember_read, codeMember_read]
  constructor
  · rintro ⟨A, hA, member⟩
    refine ⟨A.val, hA, fun t ht => ?_⟩
    let p := memberPoint A t ht
    obtain ⟨x, y, left, right, hit⟩ := member p ht
    exact ⟨x.val, y.val, (TransitiveClass.entry_iff f p x).mp left, (TransitiveClass.entry_iff g p y).mp right, hit⟩
  · rintro ⟨A, hA, member⟩
    refine ⟨memberPoint U A hA, hA, fun t ht => ?_⟩
    obtain ⟨x, y, left, right, hit⟩ := member t.val ht
    let p : Point := ⟨x, (TransitiveClass.pair_components f left).2⟩
    let q : Point := ⟨y, (TransitiveClass.pair_components g right).2⟩
    exact ⟨p, q, (TransitiveClass.entry_iff f t p).mpr left, (TransitiveClass.entry_iff g t q).mpr right, hit⟩

private theorem admissible_read {M : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (X f : M) :
    Admissible X f ↔ RelativeConstructible X f ∧ f ∈ range f ^ X ∧
      ∀ y ∈ range f, RelativeConstructible X y := by
  simp [Admissible, constructibleFunctionDef, relativeConstructible_defines.iff, functionGraph_defines.iff,
    range.defined.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

/-- The admissible functions are the same when the constructible base
and all ordinals are present. -/
theorem class_admissible_iff (X f : Point) (transitive : IsTransitive X.val)
    (ordinals : ∀ a : Ordinal V, P (a : V)) : Admissible X f ↔ Admissible X.val f.val := by
  rw [admissible_read, admissible_read]
  have constructed := TransitiveClass.constructible_iff X transitive ordinals
  refine and_congr (constructed f) (and_congr ?_ ?_)
  · exact (TransitiveClass.function_iff f X (range f)).trans (by rw [TransitiveClass.range_val])
  · constructor
    · intro all y hy
      have hy' : y ∈ (range f).val := (TransitiveClass.range_val f).symm ▸ hy
      let p := memberPoint (range f) y hy'
      exact (constructed p).mp (all p hy')
    · intro all y hy
      have hy' : y.val ∈ range f.val := TransitiveClass.range_val f ▸ (show y.val ∈ (range f).val from hy)
      exact (constructed y).mpr (all _ hy')

theorem admissible_in_class (X : Point) (transitive : IsTransitive X.val)
    (ordinals : ∀ a : Ordinal V, P (a : V)) {f : V} (present : Admissible X.val f) : P f :=
  TransitiveClass.contains_constructible X transitive ordinals
    ((admissible_read X.val f).mp present).1

end OpenTuring.Theory.I0
