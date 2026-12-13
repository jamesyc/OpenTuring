module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingEnumeration
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingLevyColumn
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingTheta

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Choice (compose_onto definable_ordinal_selector)
open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.OrdinalChoice OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- No shorter ordinal sequence is cofinal in γ. This internal
regularity statement avoids metatheoretic cardinal arithmetic. -/
@[expose] def RegularLength (γ : V) : Prop :=
  ∀ α ∈ γ, ∀ f ∈ γ ^ α, ∃ β ∈ γ, range f ⊆ β

private theorem bound_values {γ α : V} (reg : RegularLength γ) (before : α ∈ γ)
    (F : V → V) (defined : ℒₛₑₜ-function₁[V] F) (inside : ∀ i ∈ α, F i ∈ γ) :
    ∃ β ∈ γ, ∀ i ∈ α, F i ∈ β := by
  let f := functionGraphOver α F defined
  have fn : f ∈ γ ^ α := functionGraphOver_function α γ F defined inside
  obtain ⟨β,hβ,all⟩ := reg α before f fn
  exact ⟨β,hβ,fun i hi => all _ (mem_range_of_kpair_mem ((functionGraphOver_apply α F defined i _).mpr ⟨hi,rfl⟩))⟩

private theorem bound_matrix (γ α β : Ordinal V) (reg : RegularLength γ.val) (ha : α < γ) (hb : β < γ)
    (F : V → V) (defined : ℒₛₑₜ-function₁[V] F)
    (inside : ∀ i ∈ α.val, ∀ j ∈ β.val, F (⟨i,j⟩ₖ : V) ∈ γ.val) :
    ∃ δ ∈ γ.val, ∀ i ∈ α.val, ∀ j ∈ β.val, F (⟨i,j⟩ₖ : V) ∈ δ := by
  let row (i d : V) := d ∈ γ.val ∧ ∀ j ∈ β.val, F (⟨i,j⟩ₖ : V) ∈ d
  have rowDef : ℒₛₑₜ-relation[V] row := by unfold row; definability
  obtain ⟨cap,capDef,select⟩ := definable_ordinal_selector row rowDef
  have correct (i : V) (hi : i ∈ α.val) : row i (cap i) := by
    obtain ⟨d,hd,bounds⟩ := bound_values reg hb (fun j => F (⟨i,j⟩ₖ : V)) (by definability) (inside i hi)
    exact ((select i).resolve_right (fun h => h.1 ⟨d,γ.ordinal.of_mem hd,hd,bounds⟩)).2.1
  obtain ⟨δ,hδ,all⟩ := bound_values reg ha cap capDef (fun i hi => (correct i hi).1)
  exact ⟨δ,hδ,fun i hi j hj => (γ.ordinal.of_mem hδ).toIsTransitive.transitive _ (all i hi) _ ((correct i hi).2 j hj)⟩

/-- The image of a rectangle of two shorter ordinals has size below
a regular γ. Row bounds rule out an injection from γ; the image is
well orderable by the ordinary ordinal product enumeration. -/
theorem small_of_rectangle {γ α β : Ordinal V} (reg : RegularLength γ.val) (positive : (0 : V) ∈ γ.val)
    (ha : α < γ) (hb : β < γ) {D e : V} (fn : e ∈ D ^ (α.val ×ˢ β.val)) (onto : range e = D) :
    SmallDomain γ.val D := by
  by_cases pop : IsNonempty D
  · obtain ⟨ζ,u,uf,uo⟩ := Collapse.ordinal_product_enumeration α β
    have dc := history_choice_on_of_enumeration γ ζ (compose_function uf fn) (compose_onto fn uo onto)
    obtain ⟨δ,hδ,q,qf,qo⟩ := enumerate_before_of_no_injection γ pop dc (by
      rintro ⟨g,gf,injects⟩
      let pred (z k : V) := k ∈ γ.val ∧ (⟨k,value e z⟩ₖ : V) ∈ g
      have defPred : ℒₛₑₜ-relation[V] pred := by unfold pred; definability
      obtain ⟨index,indexDef,reads⟩ := definable_ordinal_selector pred defPred
      have small (z : V) : index z ∈ γ.val := by
        rcases reads z with ⟨_,⟨inside,_⟩,_⟩ | ⟨_,eq⟩
        · exact inside
        · exact eq.symm ▸ positive
      obtain ⟨δ,hδ,bounds⟩ := bound_matrix γ α β reg ha hb index indexDef (fun _ _ _ _ => small _)
      letI := IsFunction.of_mem fn
      obtain ⟨z,atZ⟩ := mem_range_iff.mp (onto.symm ▸ (mem_of_mem_functions gf (function_value_entry gf hδ)).2)
      obtain ⟨i,hi,j,hj,rfl⟩ := mem_prod_iff.mp (mem_of_mem_functions fn atZ).1
      let p : V := ⟨i,j⟩ₖ
      have possible : pred p δ := ⟨hδ,(value_of_entry atZ).symm ▸ function_value_entry gf hδ⟩
      have actual := ((reads p).resolve_right (fun h => h.1 ⟨δ,γ.ordinal.of_mem hδ,possible⟩)).2.1
      have eq := injects (index p) δ (value e p) actual.2 possible.2
      exact mem_irrefl δ (eq ▸ bounds i hi j hj))
    exact ⟨δ,hδ,q,qf,qo⟩
  · have empty : D = ∅ := Classical.byContradiction (fun h => pop (ne_empty_iff_isNonempty.mp h))
    exact ⟨∅,positive,∅,by simp [empty],by simp [empty]⟩

/-- A union of α sets of size below regular γ is small when α<γ and
α-history choice is available. Choice is used to select the individual
short listings; regularity bounds all their lengths at once. -/
theorem small_indexed_union {γ α : Ordinal V} (reg : RegularLength γ.val) (positive : (0 : V) ∈ γ.val)
    (ha : α < γ) (dc : HistoryChoice α.val) (S : V → V) (defined : ℒₛₑₜ-function₁[V] S)
    (small : ∀ i ∈ α.val, SmallDomain γ.val (S i)) :
    SmallDomain γ.val (⋃ˢ repl S defined α.val) := by
  classical
  let D := ⋃ˢ repl S defined α.val
  have inD (x : V) : x ∈ D ↔ ∃ i ∈ α.val, x ∈ S i := by
    constructor
    · intro h
      obtain ⟨B,hB,hx⟩ := mem_sUnion_iff.mp h
      obtain ⟨i,hi,rfl⟩ := (repl_spec defined).mp hB
      exact ⟨i,hi,hx⟩
    · rintro ⟨i,hi,hx⟩
      exact mem_sUnion_iff.mpr ⟨S i,(repl_spec defined).mpr ⟨i,hi,rfl⟩,hx⟩
  by_cases inhabited : IsNonempty D
  · obtain ⟨fallback,hasFallback⟩ := inhabited.nonempty
    let E := ℘ (γ.val ×ˢ D)
    let chart (i q : V) := domain q ∈ γ.val ∧ q ∈ (S i) ^ domain q ∧ range q = S i
    have defChart : ℒₛₑₜ-relation[V] chart := by unfold chart; definability
    have candidates (i : V) (hi : i ∈ α.val) : ∃ q ∈ E, chart i q := by
      obtain ⟨k,hk,q,fn,onto⟩ := small i hi
      refine ⟨q,mem_power_iff.mpr (fun p hp => ?_),?_⟩
      · obtain ⟨j,hj,x,hx,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fn p hp)
        exact mem_prod_iff.mpr ⟨j,γ.ordinal.toIsTransitive.transitive k hk j hj,x,(inD x).mpr ⟨i,hi,hx⟩,rfl⟩
      · simpa only [chart,domain_eq_of_mem_function fn] using And.intro hk (And.intro fn onto)
    obtain ⟨list,lf,all⟩ := choose_at_indices α (show IsNonempty E from ⟨∅,mem_power_iff.mpr (empty_subset _)⟩) (dc E) chart defChart candidates
    obtain ⟨b,hb,spans⟩ := bound_values reg ha (fun i => domain (value list i)) (by definability) (fun i hi => (all i hi).1)
    let β := (γ.ordinal.of_mem hb).toOrdinal
    let atRow (z : V) := value list (kpair.π₁ z)
    let read (z : V) := if kpair.π₂ z ∈ domain (atRow z) then value (atRow z) (kpair.π₂ z) else fallback
    have readDef : ℒₛₑₜ-function₁[V] read := by
      let R (out z : V) := (kpair.π₂ z ∈ domain (atRow z) ∧ out = value (atRow z) (kpair.π₂ z)) ∨
        (kpair.π₂ z ∉ domain (atRow z) ∧ out = fallback)
      have d : ℒₛₑₜ-relation[V] R := by unfold R atRow; definability
      exact d.of_iff fun v => by by_cases h : kpair.π₂ (v 1) ∈ domain (atRow (v 1)) <;> simp [R,read,h]
    let inputs := α.val ×ˢ β.val
    let table := functionGraphOver inputs read readDef
    have typed : table ∈ D ^ inputs := by
      apply functionGraphOver_function
      intro p hp
      obtain ⟨i,hi,j,hj,rfl⟩ := mem_prod_iff.mp hp
      by_cases active : j ∈ domain (value list i)
      · have valueIn := (mem_of_mem_functions (all i hi).2.1 (function_value_entry (all i hi).2.1 active)).2
        simpa only [read,atRow,kpair.π₁_kpair,kpair.π₂_kpair,ite_eq_left active] using (inD _).mpr ⟨i,hi,valueIn⟩
      · simpa only [read,atRow,kpair.π₁_kpair,kpair.π₂_kpair,ite_eq_right active] using hasFallback
    apply small_of_rectangle reg positive ha (show β < γ from hb) typed
    apply subset_antisymm (range_subset_of_mem_function typed)
    intro x hx
    obtain ⟨i,hi,xIn⟩ := (inD x).mp hx
    obtain ⟨j,hit⟩ := mem_range_iff.mp ((all i hi).2.2.symm ▸ xIn)
    have active := mem_domain_of_kpair_mem hit
    have hj := β.ordinal.toIsTransitive.transitive _ (spans i hi) j active
    letI := IsFunction.of_mem (all i hi).2.1
    exact mem_range_of_kpair_mem ((functionGraphOver_apply inputs read readDef (⟨i,j⟩ₖ : V) x).mpr
      ⟨mem_prod_iff.mpr ⟨i,hi,j,hj,rfl⟩,by simp only [read,atRow,kpair.π₁_kpair,kpair.π₂_kpair,ite_eq_left active,value_of_entry hit]⟩)
  · have empty : D = ∅ := Classical.byContradiction (fun ne => inhabited (ne_empty_iff_isNonempty.mp ne))
    change SmallDomain γ.val D
    rw [empty]
    exact ⟨∅,positive,∅,by simp,by simp⟩

end OpenTuring.SetTheory.Forcing
