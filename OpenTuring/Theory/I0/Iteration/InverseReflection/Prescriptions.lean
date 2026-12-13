module
public import OpenTuring.SetTheory.Recursion.FoundationSequences
public import OpenTuring.Theory.I0.Iteration.Limit.FiniteTails
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Core
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Agreement
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Continuity

public section


open OpenTuring.SetTheory.Recursion (seq_function_into)

open OpenTuring.SetTheory.Graphs (function_value_entry)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.Graphs
open OpenTuring.OmegaInterpretation (add add_succ succ_add add_mem_omega)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem prefix_all_definable : ℒₛₑₜ-function₃[V] (inversePrefix : V → V → V → V) := by
  let law : SetTheorySemisentence 4 := “y S h n. !prefixBlueprint.resultDef y n S h”
  apply DefinedFunction.to_definable (φ := law)
  refine .mk fun v => ?_
  simp only [law,Semiformula.eval_substs,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]
  have r := (prefixConstruction.result_defined (V := V)).iff ![v 0,v 3,v 1,v 2]
  have env : (fun i : Fin 2 => (![v 0,v 3,v 1,v 2] : Fin 4 → V) i.succ.succ) = ![v 1,v 2] := by funext i; fin_cases i <;> rfl
  change prefixBlueprint.resultDef.Evalb ![v 0,v 3,v 1,v 2] ↔ v 0 = prefixConstruction.result _ (v 3) at r
  rw [env] at r
  simpa [Semiformula.Evalb.eq_1,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const,inversePrefix] using r

theorem prefix_from_zero {S h n : V} (hn : n ∈ (ω : V)) : inversePrefix S (finiteTail h 0) n = inversePrefix S h n :=
  prefix_eq_of_agreement S _ _ n hn (fun i hi => by
    rw [finiteTail_at _ _ ((IsOrdinal.ω (V := V)).toIsTransitive.transitive n hn i hi),OpenTuring.OmegaInterpretation.zero_add i ((IsOrdinal.ω (V := V)).toIsTransitive.transitive n hn i hi)])

private theorem tail_system {S maps : V} (sys : CarrierSystem S maps) {n : V} (hn : n ∈ (ω : V)) :
    CarrierSystem S (finiteTail maps n) := by
  constructor
  · intro i hi
    rw [finiteTail_at _ _ hi]
    exact sys.function _ (add_mem_omega n i hn hi)
  · intro i hi
    rw [finiteTail_at _ _ hi]
    exact sys.compares _ (add_mem_omega n i hn hi)

private theorem prefix_id {S h x : V} (hx : x ∈ S) : value (inversePrefix S h 0) x = x := by
  rw [inversePrefix_zero]
  exact value_of_entry (kpair_mem_identity_iff.mpr ⟨hx,rfl⟩)

/-- Splitting an inverse composition at its leftmost factor. -/
theorem split_inverse_prefix {S h n : V} (sys : CarrierSystem S h) (hn : n ∈ (ω : V)) :
    ∀ m ∈ (ω : V), ∀ x ∈ S,
      value (inversePrefix S (finiteTail h n) (SetTheory.succ m)) x =
        value (znth h n) (value (inversePrefix S (finiteTail h (SetTheory.succ n)) m) x) := by
  let old := finiteTail h n
  let next := finiteTail h (SetTheory.succ n)
  have one := tail_system sys hn
  have two := tail_system sys (ω_succ_closed hn)
  let P (m : V) := ∀ x ∈ S, value (inversePrefix S old (SetTheory.succ m)) x = value (znth h n) (value (inversePrefix S next m) x)
  have d : ℒₛₑₜ-predicate[V] P := by
    have := inversePrefix_definable S old
    have := inversePrefix_definable S next
    unfold P
    definability
  apply naturalNumber_induction P d
  · intro x hx
    have input := value_mem_range (one.function 0 zero_mem_ω) hx
    have inside := range_subset_of_mem_function (one.function 0 zero_mem_ω) _ input
    rw [prefix_apply one zero_mem_ω hx,prefix_id inside,prefix_id hx,finiteTail_at _ _ zero_mem_ω,OpenTuring.OmegaInterpretation.add_zero]
  · intro m hm ih x hx
    let t := SetTheory.succ m
    have ht := ω_succ_closed hm
    have inner : value (znth old t) x ∈ S := (mem_of_mem_functions (one.function t ht) (function_value_entry (one.function t ht) hx)).2
    have same : znth next m = znth old t := finiteTail_shift h n hm
    rw [prefix_apply one ht hx,ih _ inner,prefix_apply two hm hx,same]

/-- The arguments the n-th root must agree on. The last cutoff is n+1+m
and the intervening factors act in inverse-composition order. -/
@[expose] noncomputable def prescribedArgument (S h tests n m : V) : V :=
  value (inversePrefix S (finiteTail h (SetTheory.succ n)) m) (znth tests (add (SetTheory.succ n) m))

private theorem prescribed_definable (S h tests n : V) : ℒₛₑₜ-function₁[V] (prescribedArgument S h tests n) := by
  have := inversePrefix_definable S (finiteTail h (SetTheory.succ n))
  unfold prescribedArgument
  definability

/-- All the prescribed arguments form a single sequence in the rank
carrier when the factors map the lower rank into itself. -/
theorem prescribed_sequence {S h W tests n : V} (sys : CarrierSystem S h) (hn : n ∈ (ω : V)) (sub : W ⊆ S)
    (inputs : ∀ t ∈ (ω : V), znth tests t ∈ W) (images : ∀ t ∈ (ω : V), ∀ x ∈ W, value (znth h t) x ∈ W)
    (nat : (ω : V) ⊆ W) (pairs : ∀ a ∈ W, ∀ b ∈ W, (⟨a,b⟩ₖ : V) ∈ W) :
    ∃ args ∈ ℘ W, Seq args ∧ lh args = (ω : V) ∧ ∀ m ∈ (ω : V), znth args m = prescribedArgument S h tests n m := by
  let start := SetTheory.succ n
  let tail := finiteTail h start
  have hs := ω_succ_closed hn
  have system := tail_system sys hs
  let P (m : V) := ∀ x ∈ W, value (inversePrefix S tail m) x ∈ W
  have defP : ℒₛₑₜ-predicate[V] P := by have := inversePrefix_definable S tail; unfold P; definability
  have stays : ∀ i ∈ (ω : V), P i := by
    apply naturalNumber_induction P defP
    · intro x hx
      rw [prefix_id (sub x hx)]
      exact hx
    · intro m hm ih x hx
      rw [prefix_apply system hm (sub x hx)]
      apply ih
      rw [finiteTail_at _ _ hm]
      exact images _ (add_mem_omega start m hs hm) x hx
  obtain ⟨args,seq,len,reads⟩ := sequence_of_natural_function _ (prescribed_definable S h tests n)
  refine ⟨args,mem_power_iff.mpr ?_,seq,len,reads⟩
  intro p hp
  obtain ⟨i,hi,y,_,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function (seq_function_into seq (subset_refl _)) _ hp)
  have time := len ▸ hi
  have eq := (seq.znth_eq_of_mem hp).symm.trans (reads i time)
  exact pairs i (nat i time) y (eq.symm ▸ stays i time _ (inputs _ (add_mem_omega start i hs time)))

/-- Local agreement at every prescribed argument implies agreement
of the complete old and new prefixes on every bounded test. -/
theorem replacement_prefix_agreement {S old new tests : V} (base : CarrierSystem S old) (root : CarrierSystem S new)
    (inside : ∀ t ∈ (ω : V), znth tests t ∈ S)
    (agrees : ∀ n ∈ (ω : V), ∀ m ∈ (ω : V),
      value (znth new n) (prescribedArgument S old tests n m) = value (znth old n) (prescribedArgument S old tests n m)) :
    ∀ m ∈ (ω : V), ∀ n ∈ (ω : V),
      value (inversePrefix S (finiteTail new n) m) (znth tests (add n m)) =
        value (inversePrefix S (finiteTail old n) m) (znth tests (add n m)) := by
  let P (m : V) := ∀ n ∈ (ω : V), value (inversePrefix S (finiteTail new n) m) (znth tests (add n m)) =
    value (inversePrefix S (finiteTail old n) m) (znth tests (add n m))
  have defP : ℒₛₑₜ-predicate[V] P := by
    have := prefix_all_definable (V := V)
    have := finiteTail_definable old
    have := finiteTail_definable new
    unfold P
    definability
  apply naturalNumber_induction P defP
  · intro n hn
    have present := inside _ (add_mem_omega n 0 hn zero_mem_ω)
    rw [prefix_id present,prefix_id present]
  · intro m hm ih n hn
    have ht := ω_succ_closed hm
    have present := inside _ (add_mem_omega n _ hn ht)
    rw [split_inverse_prefix root hn m hm _ present,split_inverse_prefix base hn m hm _ present]
    have eq : add n (SetTheory.succ m) = add (SetTheory.succ n) m := (add_succ n m hm).trans (succ_add n m hm).symm
    rw [eq,ih _ (ω_succ_closed hn)]
    exact agrees n hn m hm

end OpenTuring.Theory.I0.Iteration.InverseReflection
