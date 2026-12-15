module
public import OpenTuring.SetTheory.Supported.SmallDescriptors
public import OpenTuring.SetTheory.Supported.Decoding
public import OpenTuring.SetTheory.Supported.Automorphisms

/-! The path structure at a level reads only the proper lower code sets.
Extending an internal history therefore preserves its existing colours,
partial isomorphisms, and represented automorphism group. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem descriptor_books_congr {pool first second level code tuple : V}
    (same : level ≠ 0 → value first level = value second level) :
    Descriptor pool first level code tuple ↔ Descriptor pool second level code tuple := by
  by_cases proper : level = 0
  · simp only [Descriptor, proper, ne_eq, not_true_eq_false, false_and, or_false]
  · simp only [Descriptor, same proper]

theorem coloured_books_congr {pool first second height token : V}
    (same : ∀ level ∈ height, level ≠ 0 → value first level = value second level) :
    Coloured pool first height token ↔ Coloured pool second height token := by
  have forward {one two : V}
      (agrees : ∀ level ∈ height, level ≠ 0 → value one level = value two level)
      (coloured : Coloured pool one height token) : Coloured pool two height token := by
    obtain ⟨data, nonempty, different, below, descriptor⟩ := coloured.parameters
    exact ⟨coloured.1, coloured.2.1, _, _, _, _, _, data, nonempty, different, below,
      (descriptor_books_congr (agrees _ coloured.source_below)).mp descriptor⟩
  exact ⟨forward same, forward (fun level member proper => (same level member proper).symm)⟩

theorem coordinateChildren_books_congr {pool first second height token : V}
    (same : ∀ level ∈ height, level ≠ 0 → value first level = value second level) :
    coordinateChildren pool first height token = coordinateChildren pool second height token := by
  have colours : Coloured pool first height token ↔ Coloured pool second height token := coloured_books_congr same
  by_cases old : Coloured pool first height token
  · rw [coordinateChildren_of_coloured old, coordinateChildren_of_coloured (colours.mp old)]
  · rw [coordinateChildren_of_uncoloured old,
      coordinateChildren_of_uncoloured (fun new => old (colours.mpr new))]

theorem closedTokens_books_congr {pool first second height points : V}
    (same : ∀ level ∈ height, level ≠ 0 → value first level = value second level) :
    ClosedTokens pool first height points ↔ ClosedTokens pool second height points := by
  simp only [ClosedTokens, coordinateChildren_books_congr same]

theorem PartialIso.books_congr {pool first second height graph : V}
    (same : ∀ level ∈ height, level ≠ 0 → value first level = value second level)
    (iso : PartialIso pool first height graph) : PartialIso pool second height graph where
  function := iso.function
  injective := iso.injective
  sourceClosed := (closedTokens_books_congr same).mp iso.sourceClosed
  targetClosed := (closedTokens_books_congr same).mp iso.targetClosed
  data := by
    intro source target edge
    have original := iso.data source target edge
    exact ⟨original.1, original.2.1,
      (coloured_books_congr same).symm.trans (original.2.2.1.trans (coloured_books_congr same)),
      fun coloured => original.2.2.2 ((coloured_books_congr same).mpr coloured)⟩
  incidence := iso.incidence

theorem Automorphism.books_congr {pool first second height graph : V}
    (same : ∀ level ∈ height, level ≠ 0 → value first level = value second level)
    (auto : Automorphism pool first height graph) : Automorphism pool second height graph :=
  ⟨auto.toPartialIso.books_congr same, auto.domain_eq, auto.range_eq⟩

theorem automorphisms_books_congr {pool first second height : V}
    (same : ∀ level ∈ height, level ≠ 0 → value first level = value second level) :
    automorphisms pool first height = automorphisms pool second height := by
  apply mem_ext_iff.mpr
  intro graph
  simp only [mem_automorphisms]
  exact ⟨fun auto => auto.books_congr same,
    fun auto => auto.books_congr (fun level member proper => (same level member proper).symm)⟩

theorem descriptorDomain_books_congr {order : DefinableGlobalWellOrder V}
    {pool first second level : V} (closed : ClosedPool order pool)
    (same : level ≠ 0 → value first level = value second level) :
    descriptorDomain pool first level = descriptorDomain pool second level := by
  apply mem_ext_iff.mpr
  intro pair
  have forward {one two : V} (agrees : level ≠ 0 → value one level = value two level)
      (member : pair ∈ descriptorDomain pool one level) : pair ∈ descriptorDomain pool two level := by
    have source := descriptorDomain_pair member
    rw [source.1]
    exact (descriptorDomain_reads closed).mpr ((descriptor_books_congr agrees).mp source.2)
  exact ⟨forward same, forward (fun proper => (same proper).symm)⟩

theorem rawDecoder_books_congr {order : DefinableGlobalWellOrder V} {pool first second : V}
    (closed : ClosedPool order pool) : rawDecoder pool first = rawDecoder pool second := by
  have domains := descriptorDomain_books_congr (first := first) (second := second) (level := 0)
    closed (fun impossible => (impossible rfl).elim)
  simp only [rawDecoder, domains]

end OpenTuring.SetTheory.Supported
