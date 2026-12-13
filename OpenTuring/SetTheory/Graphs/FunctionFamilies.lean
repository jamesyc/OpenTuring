module
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.SetTheory.Recursion.FoundationGraphIteration

@[expose] public section
namespace OpenTuring.SetTheory.Graphs
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def historySpace (height X : V) : V := ⋃ˢ repl (fun α : V => X ^ α) (by definability) height

theorem mem_historySpace {height X f : V} : f ∈ historySpace height X ↔ ∃ α ∈ height, f ∈ X ^ α := by
  rw [historySpace, mem_sUnion_iff]
  constructor
  · rintro ⟨space, inRange, hf⟩
    obtain ⟨α, hα, rfl⟩ := (repl_spec _).mp inRange
    exact ⟨α, hα, hf⟩
  · rintro ⟨α, hα, hf⟩
    exact ⟨X ^ α, (repl_spec _).mpr ⟨α, hα, rfl⟩, hf⟩

noncomputable def functionGraphOver (A : V) (F : V → V) (defined : ℒₛₑₜ-function₁[V] F) : V :=
  repl (fun t => ⟨t, F t⟩ₖ) (by letI := defined; definability) A

theorem mem_functionGraphOver (A : V) (F : V → V) (defined : ℒₛₑₜ-function₁[V] F) (p : V) :
    p ∈ functionGraphOver A F defined ↔ ∃ t ∈ A, p = ⟨t, F t⟩ₖ := repl_spec _

theorem functionGraphOver_apply (A : V) (F : V → V) (defined : ℒₛₑₜ-function₁[V] F) (t y : V) :
    (⟨t, y⟩ₖ : V) ∈ functionGraphOver A F defined ↔ t ∈ A ∧ y = F t := by
  rw [mem_functionGraphOver]
  constructor
  · rintro ⟨x, hx, eq⟩
    obtain ⟨rfl, assigned⟩ := kpair_inj eq
    exact ⟨hx, assigned⟩
  · rintro ⟨ht, rfl⟩
    exact ⟨t, ht, rfl⟩

theorem functionGraphOver_function (A B : V) (F : V → V) (defined : ℒₛₑₜ-function₁[V] F)
    (bounded : ∀ t ∈ A, F t ∈ B) : functionGraphOver A F defined ∈ B ^ A := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨t, member, rfl⟩ := (mem_functionGraphOver A F defined p).mp hp
    exact mem_prod_iff.mpr ⟨t, member, F t, bounded t member, rfl⟩
  · intro t member
    exact ⟨F t, (functionGraphOver_apply A F defined t _).mpr ⟨member, rfl⟩,
      fun y pair => ((functionGraphOver_apply A F defined t y).mp pair).2⟩

/-- A directed union of partial functions is a function on the union of
their domains, including when that domain is empty. -/
theorem directed_union_function {D Y F : V}
    (stages : ∀ f ∈ F, domain f ⊆ D ∧ f ∈ Y ^ domain f)
    (directed : ∀ f ∈ F, ∀ g ∈ F, ∃ h ∈ F, f ⊆ h ∧ g ⊆ h)
    (covers : ∀ i ∈ D, ∃ f ∈ F, i ∈ domain f) : (⋃ˢ F) ∈ Y ^ D := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨f,hf,hit⟩ := mem_sUnion_iff.mp hp
    obtain ⟨i,hi,y,hy,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function (stages f hf).2 p hit)
    exact mem_prod_iff.mpr ⟨i,(stages f hf).1 i hi,y,hy,rfl⟩
  · intro i hi
    obtain ⟨f,hf,found⟩ := covers i hi
    obtain ⟨y,hy⟩ := mem_domain_iff.mp found
    refine ⟨y,mem_sUnion_iff.mpr ⟨f,hf,hy⟩,fun z hz => ?_⟩
    obtain ⟨g,hg,hit⟩ := mem_sUnion_iff.mp hz
    obtain ⟨h,hh,lf,rg⟩ := directed f hf g hg
    letI := IsFunction.of_mem (stages h hh).2
    exact IsFunction.unique (rg _ hit) (lf _ hy)


theorem value_of_entry {f q y : V} [IsFunction f] (h : ⟨q,y⟩ₖ ∈ f) : value f q = y :=
  OpenTuring.SetTheory.Recursion.value_eq_of_unique h (fun _ hy => IsFunction.unique hy h)

theorem function_value_entry {g A Y x : V} (fn : g ∈ Y ^ A) (hx : x ∈ A) :
    (⟨x, value g x⟩ₖ : V) ∈ g := by
  letI := IsFunction.of_mem fn
  obtain ⟨y,_,hit⟩ := exists_of_mem_function fn x hx
  rwa [value_of_entry hit]

end OpenTuring.SetTheory.Graphs
