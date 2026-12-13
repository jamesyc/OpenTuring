module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Freezing
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Prescriptions

public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.Theory.I0.Iteration

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Pack the countably many prescribed arguments for each frozen source
into one internally finite tuple of subsets of W. Every reserve model
containing the carrier contains this tuple. -/
theorem finite_prescriptions {S W old cuts p A C : V} (n : V) (hn : n ∈ (ω : V))
    (sys : CarrierSystem S old) (sub : W ⊆ S) (nat : (ω : V) ⊆ W)
    (pairs : ∀ a ∈ W, ∀ b ∈ W, (⟨a,b⟩ₖ : V) ∈ W)
    (images : ∀ t ∈ (ω : V), ∀ x ∈ W, value (znth old t) x ∈ W)
    (small : ∀ x ∈ A, ∀ t ∈ (ω : V), x ∩ znth cuts t ∈ W)
    (finite : FiniteSupport p) (entries : p ⊆ A ×ˢ C) :
    ∃ table, table ∈ OpenTuring.SetTheory.Coding.FormulaWords.tupleUniverse (℘ W) ∧
      ∀ x y, (⟨x,y⟩ₖ : V) ∈ p → ∃ i ∈ lh table, ∃ slices,
        (∀ t ∈ (ω : V), znth slices t = x ∩ znth cuts t) ∧
        Seq (znth table i) ∧ lh (znth table i) = (ω : V) ∧
        ∀ m ∈ (ω : V), znth (znth table i) m = prescribedArgument S old slices n m := by
  obtain ⟨list,seq,len,allEntries⟩ := finite
  let slice (i t : V) := kpair.π₁ (znth list i) ∩ znth cuts t
  have sd : ℒₛₑₜ-function₂[V] slice := by unfold slice; definability
  let slices (i : V) := parameterGraph slice sd (ω : V) i
  have sliceDef : ℒₛₑₜ-function₁[V] slices := by
    have := parameterGraph_definable slice sd
    unfold slices
    definability
  have asSeq {f D : V} (fn : f ∈ D ^ (ω : V)) : Seq f :=
    ⟨IsFunction.of_mem fn,ω,domain_eq_of_mem_function fn,inferInstance⟩
  have sliceAt (i t : V) (ht : t ∈ (ω : V)) : znth (slices i) t = slice i t := by
    have fn := parameterGraph_function slice sd (ω : V) (range (slices i)) i
      (fun t ht => mem_range_of_kpair_mem ((parameterGraph_apply _ _ _ _ _ _).mpr ⟨ht,rfl⟩))
    exact (asSeq fn).znth_eq_of_mem ((parameterGraph_apply _ _ _ _ _ _).mpr ⟨ht,rfl⟩)
  let arg (i m : V) := prescribedArgument S old (slices i) n m
  have ad : ℒₛₑₜ-function₂[V] arg := by
    have := inversePrefix_definable S (finiteTail old (SetTheory.succ n))
    unfold arg prescribedArgument
    definability
  let column (i : V) := parameterGraph arg ad (ω : V) i
  have columnDef : ℒₛₑₜ-function₁[V] column := by
    have := parameterGraph_definable arg ad
    unfold column
    definability
  have col (i : V) (hi : i ∈ lh list) : column i ∈ ℘ W ∧ Seq (column i) ∧ lh (column i) = (ω : V) ∧
      ∀ m ∈ (ω : V), znth (column i) m = arg i m := by
    have pairIn := entries _ (allEntries ▸ mem_range_of_kpair_mem (seq.znth hi))
    obtain ⟨x,hx,y,_,eq⟩ := mem_prod_iff.mp pairIn
    have bound (t : V) (ht : t ∈ (ω : V)) : znth (slices i) t ∈ W := by
      rw [sliceAt i t ht]; simpa only [slice,eq,kpair.π₁_kpair] using small x hx t ht
    obtain ⟨args,mem,sa,la,reads⟩ := prescribed_sequence sys hn sub bound images nat pairs
    have fn := parameterGraph_function arg ad (ω : V) (range args) i (fun m hm => by
      change prescribedArgument S old (slices i) n m ∈ range args
      rw [← reads m hm]
      exact mem_range_of_kpair_mem (sa.znth (la.symm ▸ hm)))
    have sc := asSeq fn
    have lc := sc.lh_eq_of (domain_eq_of_mem_function fn)
    have atCol (m : V) (hm : m ∈ (ω : V)) := sc.znth_eq_of_mem ((parameterGraph_apply arg ad _ i m _).mpr ⟨hm,rfl⟩)
    have same := sc.eq_of_eq_of_subset sa (lc.trans la.symm) (by
      intro e he
      obtain ⟨m,hm,rfl⟩ := (mem_parameterGraph arg ad _ i _).mp he
      change (⟨m,prescribedArgument S old (slices i) n m⟩ₖ : V) ∈ args
      rw [← reads m hm]
      exact sa.znth (la.symm ▸ hm))
    have columnMem : column i ∈ ℘ W := by
      change parameterGraph arg ad (ω : V) i ∈ ℘ W
      rwa [same]
    exact ⟨columnMem,sc,lc,atCol⟩
  let table := functionGraphOver (lh list) column columnDef
  have tf := functionGraphOver_function (lh list) (℘ W) column columnDef (fun i hi => (col i hi).1)
  have st : Seq table := ⟨IsFunction.of_mem tf,lh list,domain_eq_of_mem_function tf,IsOrdinal.nat len⟩
  have lt := st.lh_eq_of (domain_eq_of_mem_function tf)
  refine ⟨table,(OpenTuring.SetTheory.Coding.FormulaWords.mem_tupleUniverse _ _).mpr ⟨st,lt.symm ▸ len,range_subset_of_mem_function tf⟩,?_⟩
  intro x y hxy
  obtain ⟨i,entry⟩ := mem_range_iff.mp (allEntries.symm ▸ hxy)
  have hi := seq.lt_lh_of_mem entry
  have coord := seq.znth_eq_of_mem entry
  have atTable := st.znth_eq_of_mem ((functionGraphOver_apply _ _ columnDef i _).mpr ⟨hi,rfl⟩)
  refine ⟨i,lt.symm ▸ hi,slices i,fun t ht => ?_,atTable.symm ▸ (col i hi).2⟩
  simp only [sliceAt i t ht,slice,coord,kpair.π₁_kpair]

end OpenTuring.Theory.I0.Iteration.InverseReflection
