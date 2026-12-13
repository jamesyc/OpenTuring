module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.Cutoffs

public section

open OpenTuring.OmegaInterpretation
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def FirstAdmissible (Q o one γ ν : V) : Prop :=
  (Admissible Q o one γ ν ∧ ∀ t ∈ ν, ¬Admissible Q o one γ t) ∨
  ((∀ t, ¬Admissible Q o one γ t) ∧ ν = ∅)

private theorem firstAdmissible_unique (Q o one γ : V) : ∃! ν, FirstAdmissible Q o one γ ν := by
  classical
  by_cases some : ∃ ν, Admissible Q o one γ ν
  · obtain ⟨ν,good⟩ := some
    obtain ⟨δ,ad,least⟩ := least_admissible good
    refine ⟨δ.val,.inl ⟨ad,fun t ht h => not_lt_of_ge (least (δ.ordinal.of_mem ht).toOrdinal h) (show _ < δ from ht)⟩,?_⟩
    intro b spec
    obtain ⟨ok,first⟩ := spec.resolve_right fun h => h.1 ν good
    have l := least ok.1.1.toOrdinal ok
    have u : ok.1.1.toOrdinal ≤ δ := le_of_not_gt fun lt => first δ.val lt ad
    exact congrArg Ordinal.val (le_antisymm u l)
  · exact ⟨∅,.inr ⟨fun t ht => some ⟨t,ht⟩,rfl⟩,fun b h => (h.resolve_left fun x => some ⟨b,x.1⟩).2⟩

/-- The zero value records a failed stage. Every nonzero value is the
least inaccessible cutoff that meets the defining forcing requirement. -/
noncomputable def nextCutoff (Q o one γ : V) : V := Classical.choose! (firstAdmissible_unique Q o one γ)

def nextCutoffDef : SetTheorySemisentence 5 :=
  “ν Q o one γ. (!admissibleDef Q o one γ ν ∧ ∀ t ∈ ν, ¬!admissibleDef Q o one γ t) ∨
    ((∀ t, ¬!admissibleDef Q o one γ t) ∧ !isEmpty ν)”

theorem nextCutoff_defines : DefinedFunction (fun v : Fin 4 → V => nextCutoff (v 0) (v 1) (v 2) (v 3)) nextCutoffDef := by
  have empty : Defined (fun a : Fin 1 → V => a 0 = ∅) isEmpty :=
    .mk fun a => by simpa [isEmpty,SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := a 0))
  refine .mk fun v => ?_
  change nextCutoffDef.Evalb v ↔ v 0 = nextCutoff (v 1) (v 2) (v 3) (v 4)
  rw [show v 0 = nextCutoff (v 1) (v 2) (v 3) (v 4) ↔ _ from
    Classical.choose!_eq_iff_right (firstAdmissible_unique (v 1) (v 2) (v 3) (v 4))]
  simp [nextCutoffDef,FirstAdmissible,admissible_defines.iff,empty.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

theorem nextCutoff_spec (Q o one γ : V) :
    let ν := nextCutoff Q o one γ
    (ν ≠ ∅ ↔ ∃ t, Admissible Q o one γ t) ∧
      (ν ≠ ∅ → Admissible Q o one γ ν ∧ ∀ t ∈ ν, ¬Admissible Q o one γ t) := by
  let ν := nextCutoff Q o one γ
  have spec : FirstAdmissible Q o one γ ν := Classical.choose!_spec (firstAdmissible_unique Q o one γ)
  rcases spec with good | none
  · have nonzero : ν ≠ ∅ := fun e => not_mem_empty (e ▸ good.1.2.1)
    exact ⟨⟨fun _ => ⟨ν,good.1⟩,fun _ => nonzero⟩,fun _ => good⟩
  · exact ⟨⟨fun h => (h none.2).elim,fun ⟨t,ok⟩ => (none.1 t ok).elim⟩,fun h => (h none.2).elim⟩

/-- On an ordinal, the least ordinal outside its surjective reach is
its successor cardinal. Foundation's order coding supplies uniqueness
in ZF without well-ordering any family of sets. -/
noncomputable def successorCardinal (a : V) : V := Classical.choose! (carrierTheta_exists_unique a)

theorem successorCardinal_spec (a : V) : CarrierTheta a (successorCardinal a) :=
  Classical.choose!_spec (carrierTheta_exists_unique a)

theorem ordinal_lt_successorCardinal (a : Ordinal V) :
    a.val ∈ successorCardinal a.val := by
  have f := identity_mem_function a.val
  apply carrierTheta_bounds_surjection (successorCardinal_spec a.val) a (subset_refl _) f
  apply mem_ext_iff.mpr
  exact fun y => ⟨range_subset_of_mem_function f y,fun hy => mem_range_of_kpair_mem (kpair_mem_identity_iff.mpr ⟨hy,rfl⟩)⟩

@[expose] noncomputable def widthAt (seed previous i : V) : V := by
  classical
  let sup := ⋃ˢ range previous
  exact if i = ∅ then seed else if i = SetTheory.succ (⋃ˢ i) then value previous (⋃ˢ i) else
    if Inaccessible sup then sup else successorCardinal sup

def widthDef : SetTheorySemisentence 4 :=
  “μ seed previous i. ∃ last s values sup, !sUnion.dfn last i ∧ !succ.dfn s last ∧
    !range.dfn values previous ∧ !sUnion.dfn sup values ∧
    ((!isEmpty i ∧ μ = seed) ∨ (¬!isEmpty i ∧ i = s ∧ !value.dfn μ previous last) ∨
     (¬!isEmpty i ∧ i ≠ s ∧ ((!inaccessibleDef sup ∧ μ = sup) ∨ (¬!inaccessibleDef sup ∧ !carrierThetaDef sup μ))))”

theorem width_defines : ℒₛₑₜ-function₃[V] widthAt via widthDef := by
  classical
  have empty : Defined (fun a : Fin 1 → V => a 0 = ∅) isEmpty :=
    .mk fun a => by simpa [isEmpty,SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := a 0))
  have th (a b : V) : CarrierTheta a b ↔ b = successorCardinal a := (Classical.choose!_eq_iff_right (carrierTheta_exists_unique a)).symm
  refine .mk fun v => ?_
  simp [widthDef,empty.iff,sUnion.defined.iff,succ.defined.iff,range.defined.iff,value.defined.iff,
    inaccessible_defines.iff,carrierTheta_defines.iff,th,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]
  simp only [← ne_empty_iff_isNonempty]
  unfold widthAt
  dsimp only
  split_ifs <;> tauto

end OpenTuring.SetTheory.Forcing.Iteration
