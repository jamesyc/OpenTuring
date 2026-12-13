module
public import OpenTuring.SetTheory.Graphs.FunctionFamilies

@[expose] public section
namespace OpenTuring.SetTheory.Choice
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- For the forcing of Schlutzenberg 8.1, one end extension can mention
a prescribed domain index and include a prescribed carrier value. -/
theorem extend_surjection_condition {θ : Ordinal V} (closed : (∀ β < θ, β.succ < θ))
    {X p i x : V} (condition : p ∈ historySpace (θ : V) X) (hi : i ∈ (θ : V)) (hx : x ∈ X) :
    ∃ q ∈ historySpace (θ : V) X, p ⊆ q ∧ i ∈ domain q ∧ x ∈ range q := by
  classical
  obtain ⟨β,hβ,fn⟩ := mem_historySpace.mp condition
  let b := (θ.ordinal.of_mem hβ).toOrdinal
  let n := (θ.ordinal.of_mem hi).toOrdinal
  let m := max b n
  have inside : m < θ := max_lt (show b < θ from hβ) (show n < θ from hi)
  have len := closed m inside
  let read (t : V) := if t ∈ β then value p t else x
  have defined : ℒₛₑₜ-function₁[V] read := by
    let R (z t : V) := (t ∈ β ∧ z = value p t) ∨ (t ∉ β ∧ z = x)
    have d : ℒₛₑₜ-relation[V] R := by unfold R; definability
    exact d.of_iff fun v => by by_cases h : v 1 ∈ β <;> simp [read,R,h]
  let q := functionGraphOver (m.succ : V) read defined
  have fn' : q ∈ X ^ (m.succ : V) := by
    apply functionGraphOver_function
    intro t _
    by_cases old : t ∈ β
    · simpa only [read,ite_eq_left old] using (mem_of_mem_functions fn (function_value_entry fn old)).2
    · simpa only [read,ite_eq_right old] using hx
  letI := IsFunction.of_mem fn
  have bBefore : b < m.succ := lt_of_le_of_lt (le_max_left b n) m.lt_succ
  have iBefore : n < m.succ := lt_of_le_of_lt (le_max_right b n) m.lt_succ
  refine ⟨q,mem_historySpace.mpr ⟨m.succ,len,fn'⟩,fun z hz => ?_,(domain_eq_of_mem_function fn').symm ▸ iBefore,?_⟩
  · obtain ⟨t,ht,y,_,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fn z hz)
    exact (functionGraphOver_apply _ _ _ _ _).mpr ⟨(le_of_lt bBefore) t ht,by
      simp only [read,ite_eq_left ht,value_of_entry hz]⟩
  · have fresh : (m : V) ∉ β := fun h => (not_lt_of_ge (le_max_left b n)) (show m < b from h)
    exact mem_range_of_kpair_mem ((functionGraphOver_apply _ _ _ (m : V) x).mpr
      ⟨m.lt_succ,by simp only [read,ite_eq_right fresh]⟩)

/-- A directed family of conditions whose domains and ranges cover the
target sets yields a surjection in the model containing that family. -/
theorem union_surjects {D X F : V}
    (pieces : ∀ p ∈ F, domain p ⊆ D ∧ p ∈ X ^ domain p)
    (directed : ∀ p ∈ F, ∀ q ∈ F, ∃ s ∈ F, p ⊆ s ∧ q ⊆ s)
    (indices : ∀ i ∈ D, ∃ p ∈ F, i ∈ domain p)
    (values : ∀ x ∈ X, ∃ p ∈ F, x ∈ range p) :
    (⋃ˢ F) ∈ X ^ D ∧ range (⋃ˢ F) = X := by
  have fn := directed_union_function pieces directed indices
  refine ⟨fn,subset_antisymm (range_subset_of_mem_function fn) (fun x hx => ?_)⟩
  obtain ⟨p,hp,found⟩ := values x hx
  obtain ⟨i,hit⟩ := mem_range_iff.mp found
  exact mem_range_of_kpair_mem (mem_sUnion_iff.mpr ⟨p,hp,hit⟩)

/-- When a directed family's domain lengths have supremum below θ,
its union is itself a condition extending all members. Regularity of
λ⁺ is used only to obtain this bound for short families. -/
theorem union_surjection_condition {θ : Ordinal V} {X F : V}
    (conditions : F ⊆ historySpace (θ : V) X)
    (directed : ∀ p ∈ F, ∀ q ∈ F, ∃ s ∈ F, p ⊆ s ∧ q ⊆ s)
    (bounded : ⋃ˢ (repl domain (by definability) F) ∈ (θ : V)) :
    (⋃ˢ F) ∈ historySpace (θ : V) X ∧ ∀ p ∈ F, p ⊆ ⋃ˢ F := by
  let lengths := repl domain (by definability) F
  have contains (p : V) (hp : p ∈ F) : domain p ∈ lengths := (repl_spec _).mpr ⟨p,hp,rfl⟩
  have fn : (⋃ˢ F) ∈ X ^ (⋃ˢ lengths) := by
    refine directed_union_function (F := F) (D := ⋃ˢ lengths) ?_ directed ?_
    · intro p hp
      obtain ⟨n,_,fn⟩ := mem_historySpace.mp (conditions p hp)
      exact ⟨fun j hj => mem_sUnion_iff.mpr ⟨domain p,contains p hp,hj⟩,(domain_eq_of_mem_function fn).symm ▸ fn⟩
    · intro i hi
      obtain ⟨n,hn,found⟩ := mem_sUnion_iff.mp hi
      obtain ⟨p,hp,rfl⟩ := (repl_spec _).mp hn
      exact ⟨p,hp,found⟩
  exact ⟨mem_historySpace.mpr ⟨_,bounded,fn⟩,fun p hp z hz => mem_sUnion_iff.mpr ⟨p,hp,hz⟩⟩

end OpenTuring.SetTheory.Choice
