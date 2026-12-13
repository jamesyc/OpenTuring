module
public import OpenTuring.Theory.I0.Seed

/-! The ultrafilter derived from a seed in the fixed carrier. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Classes (ConstructiblePoint class_zf TransitiveClass)

namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

structure ConstructibleUltrafilter (X μ : V) : Prop where
  carrier : X ∈ μ
  confined : ∀ a ∈ μ, a ⊆ X ∧ RelativeConstructible X a ∧ a ≠ ∅
  intersection : ∀ a ∈ μ, ∀ b ∈ μ, ∃ c ∈ μ, c ⊆ a ∧ c ⊆ b
  upward : ∀ a ∈ μ, ∀ b, a ⊆ b → b ⊆ X → RelativeConstructible X b → b ∈ μ
  decides : ∀ a, a ⊆ X → RelativeConstructible X a →
    a ∈ μ ∨ ∃ b ∈ μ, ∀ x ∈ X, x ∈ b ↔ x ∉ a

theorem constructibleUltrafilter_eval (X μ : V) :
    constructibleUltrafilterDef.Evalb ![X, μ] ↔ ConstructibleUltrafilter X μ := by
  have law : constructibleUltrafilterDef.Evalb ![X, μ] ↔
      X ∈ μ ∧ (∀ a ∈ μ, a ⊆ X ∧ RelativeConstructible X a ∧ a ≠ ∅) ∧
      (∀ a ∈ μ, ∀ b ∈ μ, ∃ c ∈ μ, c ⊆ a ∧ c ⊆ b) ∧
      (∀ a ∈ μ, ∀ b, a ⊆ b → b ⊆ X → RelativeConstructible X b → b ∈ μ) ∧
      ∀ a, a ⊆ X → RelativeConstructible X a → a ∈ μ ∨ ∃ b ∈ μ, ∀ x ∈ X, x ∈ b ↔ x ∉ a := by
    simp [constructibleUltrafilterDef, relativeConstructible_defines.iff, IsEmpty.defined.iff, isEmpty_iff_eq_empty]
  rw [law]
  exact ⟨fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
    fun h => ⟨h.carrier, h.confined, h.intersection, h.upward, h.decides⟩⟩

attribute [local irreducible] MapAt

/-- The sets whose images contain a specified seed form an ultrafilter
on the constructible subsets of the carrier. -/
theorem Witness.derived_ultrafilter {height κ lower X U graph : V} (w : Witness height κ lower X U graph)
    {seed : V} (inside : seed ∈ X) :
    ∃ μ, ConstructibleUltrafilter X μ ∧ ∀ a,
      a ∈ μ ↔ a ⊆ X ∧ RelativeConstructible X a ∧ ∃ b, MapAt X U a b ∧ seed ∈ b := by
  classical
  let := class_zf X
  let W := ConstructiblePoint X
  let C : W := ⟨X, base_in_class X⟩
  let S : W := ⟨seed, class_mem C.property inside⟩
  let j := w.classMap
  have fix : j C = C := Subtype.ext (w.classMap_value C w.fixesCarrier)
  let reads (a : V) := RelativeConstructible X a ∧ ∃ b, MapAt X U a b ∧ seed ∈ b
  have defines : ℒₛₑₜ-predicate[V] reads := by
    have classDef := (relativeConstructible_defines (V := V)).to_definable
    have mapDef := map_at_definable X U
    unfold reads
    definability
  let μ := sep (℘ X) reads defines
  have entry (a : V) : a ∈ μ ↔ a ⊆ X ∧ RelativeConstructible X a ∧ ∃ b, MapAt X U a b ∧ seed ∈ b := by
    simp only [μ, reads, mem_sep_iff, mem_power_iff]
  have transfers (a : W) : a.val ∈ μ ↔ a ⊆ C ∧ S ∈ j a := by
    constructor
    · intro h
      obtain ⟨sub, _, b, edge, contains⟩ := (entry a.val).mp h
      refine ⟨(TransitiveClass.subset_iff a C).mpr sub, ?_⟩
      change seed ∈ (w.classMap a).val
      rwa [w.classMap_value a edge]
    · rintro ⟨sub, found⟩
      exact (entry a.val).mpr ⟨(TransitiveClass.subset_iff a C).mp sub, a.property, (j a).val, w.classMap_at a, found⟩
  have preservesSubset (a b : W) (sub : a ⊆ b) : j a ⊆ j b := by
    have p : isSubsetOf.Evalb ![a, b] := by simpa [isSubsetOf, subset_def] using sub
    have law := (w.classMap_elementary isSubsetOf ![a,b]).mp p
    simpa [isSubsetOf, subset_def, j] using law
  have emptyDef : DefinedFunction (fun _ : Fin 0 → W => (∅ : W)) isEmpty := by
    refine .mk fun v => ?_
    simp [isEmpty]
    exact ⟨fun h => mem_ext_iff.mpr fun x => iff_of_false (h x) not_mem_empty,
      fun eq x => eq.symm ▸ not_mem_empty⟩
  have empty : j (∅ : W) = ∅ := w.classMap_definable_function emptyDef ![]
  refine ⟨μ, ⟨(transfers C).mpr ⟨subset_refl _, fix.symm ▸ (show S ∈ C from inside)⟩, ?_, ?_, ?_, ?_⟩, entry⟩
  · intro a ha
    obtain ⟨sub, known, _⟩ := (entry _).mp ha
    let p : W := ⟨a, known⟩
    refine ⟨sub, known, fun zero => ?_⟩
    have eq : p = (∅ : W) := Subtype.ext (zero.trans TransitiveClass.empty_val.symm)
    have found := ((transfers p).mp ha).2
    rw [eq, empty] at found
    exact not_mem_empty found
  · intro a ha b hb
    let p : W := ⟨a, ((entry a).mp ha).2.1⟩
    let q : W := ⟨b, ((entry b).mp hb).2.1⟩
    obtain ⟨pSub, pSeed⟩ := (transfers p).mp ha
    obtain ⟨qSub, qSeed⟩ := (transfers q).mp hb
    have inter : j (p ∩ q) = j p ∩ j q := w.classMap_definable_function inter.defined ![p, q]
    refine ⟨(p ∩ q).val, (transfers (p ∩ q)).mpr ⟨fun x hx => pSub x (mem_inter_iff.mp hx).1, ?_⟩, ?_, ?_⟩
    · rw [inter]
      exact mem_inter_iff.mpr ⟨pSeed, qSeed⟩
    · rw [TransitiveClass.inter_val]
      exact fun x hx => (mem_inter_iff.mp hx).1
    · rw [TransitiveClass.inter_val]
      exact fun x hx => (mem_inter_iff.mp hx).2
  · intro a ha b included confined known
    let p : W := ⟨a, ((entry a).mp ha).2.1⟩
    let q : W := ⟨b, known⟩
    have sub : p ⊆ q := (TransitiveClass.subset_iff p q).mpr included
    exact (transfers q).mpr ⟨(TransitiveClass.subset_iff q C).mpr confined,
      preservesSubset p q sub S ((transfers p).mp ha).2⟩
  · intro a confined known
    let p : W := ⟨a, known⟩
    by_cases measured : a ∈ μ
    · exact .inl measured
    · have misses : S ∉ j p :=
        fun h => measured ((transfers p).mpr ⟨(TransitiveClass.subset_iff p C).mpr confined, h⟩)
      have diff : j (C \ p) = C \ j p := by
        have law := w.classMap_definable_function sdiff.defined (![C,p] : Fin 2 → W)
        simpa [j, Function.comp_def, Matrix.comp_vecCons', Matrix.vec_single_eq_const, fix] using law
      refine .inr ⟨(C \ p).val, (transfers (C \ p)).mpr ⟨?_, ?_⟩, ?_⟩
      · exact fun x h => (mem_sdiff_iff.mp h).1
      · rw [diff]
        exact mem_sdiff_iff.mpr ⟨inside, misses⟩
      · intro x hx
        rw [TransitiveClass.sdiff_val, mem_sdiff_iff]
        exact and_iff_right hx

end OpenTuring.Theory.I0
