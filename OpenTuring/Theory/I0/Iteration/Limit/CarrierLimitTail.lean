module
public import OpenTuring.SetTheory.Recursion.FoundationSemantics
public import OpenTuring.Theory.I0.Iteration.Limit.CarrierLimit

public section


open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs (value_of_entry functionGraphOver functionGraphOver_apply functionGraphOver_function)
open OpenTuring.SetTheory.Recursion (union_successor)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun (a b : V) => a ∈ b)

private theorem successor_bounds {a b : V} (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) :
    SetTheory.succ a ⊆ SetTheory.succ b ↔ a ⊆ b := by
  constructor
  · intro sub
    rcases mem_succ_iff.mp (sub a (mem_succ_self a)) with rfl | before
    · exact subset_refl _
    · exact (IsOrdinal.nat hb).toIsTransitive.transitive _ before
  · intro sub x hx
    rcases mem_succ_iff.mp hx with rfl | hx
    · rcases eq_or_lt_of_le (show (IsOrdinal.nat ha).toOrdinal ≤ (IsOrdinal.nat hb).toOrdinal from sub) with same | before
      · exact mem_succ_iff.mpr (.inl (congrArg Ordinal.val same))
      · exact mem_succ_iff.mpr (.inr before)
    · exact mem_succ_iff.mpr (.inr (sub x hx))

private theorem CarrierRun.shift {X maps tail n initial f : V}
    (old : CarrierRun X maps (SetTheory.succ n) initial f)
    (hn : n ∈ (ω : V)) (shifted : ∀ i ∈ (ω : V), znth tail i = znth maps (SetTheory.succ i)) :
    ∃ g, CarrierRun X tail n initial g ∧ ∀ i ∈ (ω : V), znth g i = znth f (SetTheory.succ i) := by
  let out (i : V) := znth f (SetTheory.succ i)
  have defined : ℒₛₑₜ-function₁[V] out := by unfold out; definability
  let g := functionGraphOver (ω : V) out defined
  have fn : g ∈ X ^ (ω : V) :=
    functionGraphOver_function _ _ _ _ fun i hi => old.value_mem (ω_succ_closed hi)
  have domain := domain_eq_of_mem_function fn
  have seq : Seq g := ⟨IsFunction.of_mem fn, ω, domain, inferInstance⟩
  have reads (i : V) (hi : i ∈ (ω : V)) : znth g i = znth f (SetTheory.succ i) :=
    seq.znth_eq_of_mem ((functionGraphOver_apply _ _ _ _ _).mpr ⟨hi, rfl⟩)
  have notYet : ¬ SetTheory.succ n ⊆ (0 : V) := fun sub => by
    have impossible := sub n (mem_succ_self n)
    rw [zero_def] at impossible
    exact not_mem_empty impossible
  refine ⟨g, ⟨seq, seq.lh_eq_of domain, ?_, ?_, ?_, ?_⟩, reads⟩
  · intro y hy
    obtain ⟨x, entry⟩ := mem_range_iff.mp hy
    exact (mem_of_mem_functions fn entry).2
  · exact (reads 0 zero_mem_ω).trans ((old.before 0 zero_mem_ω notYet).trans old.first)
  · intro i hi before
    rw [reads _ (ω_succ_closed hi), reads i hi]
    exact old.before _ (ω_succ_closed hi) (fun after => before ((successor_bounds hn hi).mp after))
  · intro i hi after
    rw [reads _ (ω_succ_closed hi), reads i hi, shifted i hi]
    exact old.after _ (ω_succ_closed hi) ((successor_bounds hn hi).mpr after)

@[expose] noncomputable def shiftCarrierPair (p : V) : V := (⟨SetTheory.succ (kpair.π₁ p), kpair.π₂ p⟩ₖ : V)

private theorem shiftCarrierPair_definable : ℒₛₑₜ-function₁[V] (shiftCarrierPair : V → V) := by
  unfold shiftCarrierPair
  definability

private theorem shiftCarrierPair_mem {X p : V} (hp : p ∈ CarrierPairs X) : shiftCarrierPair p ∈ CarrierPairs X :=
  mem_prod_iff.mpr ⟨_, ω_succ_closed (time_in_pairs hp), _, value_in_pairs hp, rfl⟩

/-- Comparing positions in a tail is equivalent to comparing their
shifted positions in the full system. -/
theorem CarrierSystem.tail_compare {X maps tail p q : V} (system : CarrierSystem X maps)
    (shifted : ∀ i ∈ (ω : V), znth tail i = znth maps (SetTheory.succ i))
    {R : V → V → Prop} (defined : ℒₛₑₜ-relation[V] R)
    (preserves : ∀ t ∈ (ω : V), ∀ x ∈ X, ∀ y ∈ X,
      R x y ↔ R (value (znth maps t) x) (value (znth maps t) y))
    (hp : p ∈ CarrierPairs X) (hq : q ∈ CarrierPairs X) :
    CarrierCompare R X tail p q ↔ CarrierCompare R X maps (shiftCarrierPair p) (shiftCarrierPair q) := by
  have hp' := shiftCarrierPair_mem hp
  have hq' := shiftCarrierPair_mem hq
  obtain ⟨f, oldLeft⟩ := system.run hp'
  obtain ⟨g, oldRight⟩ := system.run hq'
  have left : CarrierRun X maps (SetTheory.succ (kpair.π₁ p)) (kpair.π₂ p) f := by
    simpa only [shiftCarrierPair, kpair.π₁_kpair, kpair.π₂_kpair] using oldLeft
  have right : CarrierRun X maps (SetTheory.succ (kpair.π₁ q)) (kpair.π₂ q) g := by
    simpa only [shiftCarrierPair, kpair.π₁_kpair, kpair.π₂_kpair] using oldRight
  obtain ⟨f', newLeft, readLeft⟩ := left.shift (time_in_pairs hp) shifted
  obtain ⟨g', newRight, readRight⟩ := right.shift (time_in_pairs hq) shifted
  obtain ⟨n, hn, pn, qn⟩ := common_time (time_in_pairs hp) (time_in_pairs hq)
  have pn' : kpair.π₁ (shiftCarrierPair p) ⊆ SetTheory.succ n := by
    simpa only [shiftCarrierPair, kpair.π₁_kpair] using (successor_bounds (time_in_pairs hp) hn).mpr pn
  have qn' : kpair.π₁ (shiftCarrierPair q) ⊆ SetTheory.succ n := by
    simpa only [shiftCarrierPair, kpair.π₁_kpair] using (successor_bounds (time_in_pairs hq) hn).mpr qn
  have tailPreserves (i : V) (hi : i ∈ (ω : V)) (x : V) (hx : x ∈ X) (y : V) (hy : y ∈ X) :
      R x y ↔ R (value (znth tail i) x) (value (znth tail i) y) := by
    rw [shifted i hi]
    exact preserves _ (ω_succ_closed hi) _ hx _ hy
  have atTail := carrierCompare_iff_at defined tailPreserves newLeft newRight hn pn qn
  have atFull := carrierCompare_iff_at defined preserves oldLeft oldRight (ω_succ_closed hn) pn' qn'
  rw [readLeft n hn, readRight n hn] at atTail
  exact atTail.trans atFull.symm

/-- A pair is bad when it belongs to a set of representatives that
has a predecessor for every member. -/
@[expose] def CarrierBad (X maps p : V) : Prop :=
  ∃ A, A ⊆ CarrierPairs X ∧ p ∈ A ∧ ∀ a ∈ A, ∃ b ∈ A, CarrierCompare E X maps b a

private def carrierMembershipDef : SetTheorySemisentence 4 :=
  carrierCompareDef (“x y. x ∈ y”)

def carrierBadDef : SetTheorySemisentence 3 :=
  “C maps p. ∃ N pairs A, !isω N ∧ !prod.dfn pairs N C ∧ !isSubsetOf A pairs ∧ p ∈ A ∧
    ∀ a ∈ A, ∃ b ∈ A, !carrierMembershipDef C maps b a”

theorem carrierBad_defines : ℒₛₑₜ-relation₃[V] CarrierBad via carrierBadDef := by
  have memDef : ℒₛₑₜ-relation[V] E via “x y. x ∈ y” := .mk fun v => by simp
  have compare : ℒₛₑₜ-relation₄[V] (CarrierCompare E) via carrierMembershipDef :=
    carrierCompare_defines memDef
  exact .mk fun v => by simp [carrierBadDef, CarrierBad, CarrierPairs, ω.defined.iff, prod.defined.iff,
    isSubsetOf, subset_def, compare.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem carrierBad_definable (X : V) : ℒₛₑₜ-relation[V] (CarrierBad X) := by
  letI := (carrierBad_defines (V := V)).to_definable
  exact DefinableRel₃.comp (P := CarrierBad) (DefinableFunction.const X)
    (DefinableFunction.projection 0) (DefinableFunction.projection 1)

private theorem compare_swap {X maps p q : V} {R : V → V → Prop} :
    CarrierCompare R X maps p q ↔ CarrierCompare (fun a b => R b a) X maps q p := by
  constructor <;>
    rintro ⟨t, ht, hp, hq, f, g, fr, gr, compare⟩ <;>
    exact ⟨t, ht, hq, hp, g, f, gr, fr, compare⟩

theorem CarrierSystem.mem_congr_right {X maps p q r : V} (system : CarrierSystem X maps)
    (hp : p ∈ CarrierPairs X) (hq : q ∈ CarrierPairs X) (hr : r ∈ CarrierPairs X)
    (same : CarrierCompare Eq X maps q r) :
    CarrierCompare E X maps p q ↔ CarrierCompare E X maps p r :=
  compare_swap.trans ((system.compare_congr_left (R := fun a b : V => b ∈ a) (by definability)
    (fun i hi a ha b hb => (system.compares i hi b hb a ha).2) hq hr hp same).trans compare_swap.symm)

theorem CarrierSystem.bad_of_agrees {X maps p q : V} (system : CarrierSystem X maps)
    (hq : q ∈ CarrierPairs X) (agrees : CarrierCompare Eq X maps p q) (bad : CarrierBad X maps p) :
    CarrierBad X maps q := by
  obtain ⟨A, bounded, inA, down⟩ := bad
  refine ⟨insert q A, ?_, mem_insert.mpr (.inl rfl), ?_⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl | inside
    · exact hq
    · exact bounded a inside
  · intro a ha
    rcases mem_insert.mp ha with rfl | inside
    · obtain ⟨b, hb, edge⟩ := down p inA
      exact ⟨b, mem_insert.mpr (.inr hb),
        (system.mem_congr_right (bounded b hb) (bounded p inA) hq agrees).mp edge⟩
    · obtain ⟨b, hb, edge⟩ := down a inside
      exact ⟨b, mem_insert.mpr (.inr hb), edge⟩

private noncomputable def tailRepresentative (maps p : V) : V := by
  classical
  exact if kpair.π₁ p = ∅ then (⟨(0 : V), value (znth maps 0) (kpair.π₂ p)⟩ₖ : V)
    else ⟨⋃ˢ (kpair.π₁ p), kpair.π₂ p⟩ₖ

private theorem tailRepresentative_definable (maps : V) : ℒₛₑₜ-function₁[V] (tailRepresentative maps) := by
  classical
  let reads (out p : V) :=
    (kpair.π₁ p = ∅ ∧ out = (⟨(0 : V), value (znth maps 0) (kpair.π₂ p)⟩ₖ : V)) ∨
    (kpair.π₁ p ≠ ∅ ∧ out = (⟨⋃ˢ (kpair.π₁ p), kpair.π₂ p⟩ₖ : V))
  have defR : ℒₛₑₜ-relation[V] reads := by unfold reads; definability
  exact defR.of_iff fun _ => eq_ite_iff

theorem natural_zero_or_succ : ∀ n ∈ (ω : V), n = (0 : V) ∨ ∃ m ∈ (ω : V), n = SetTheory.succ m := by
  let P (n : V) := n = (0 : V) ∨ ∃ m ∈ (ω : V), n = SetTheory.succ m
  apply naturalNumber_induction P (by unfold P; definability)
  · exact .inl rfl
  · exact fun n hn _ => .inr ⟨n, hn, rfl⟩

private theorem tailRepresentative_shift {X maps p : V} (hp : p ∈ CarrierPairs X) :
    tailRepresentative maps (shiftCarrierPair p) = p := by
  obtain ⟨n, hn, x, _, rfl⟩ := mem_prod_iff.mp hp
  have different : SetTheory.succ n ≠ ∅ := fun equal => not_mem_empty (equal ▸ mem_succ_self n)
  simp [tailRepresentative, shiftCarrierPair, different, union_successor (IsOrdinal.nat hn)]

private theorem CarrierSystem.tailRepresentative_spec {X maps p : V}
    (system : CarrierSystem X maps) (hp : p ∈ CarrierPairs X) :
    tailRepresentative maps p ∈ CarrierPairs X ∧
      CarrierCompare Eq X maps (shiftCarrierPair (tailRepresentative maps p)) p := by
  obtain ⟨n, hn, x, hx, rfl⟩ := mem_prod_iff.mp hp
  rcases natural_zero_or_succ n hn with rfl | ⟨i, hi, rfl⟩
  · obtain ⟨z, hz, edge⟩ := exists_of_mem_function (system.function 0 zero_mem_ω) x hx
    letI := IsFunction.of_mem (system.function 0 zero_mem_ω)
    have read : value (znth maps 0) x = z := value_of_entry edge
    have inv : tailRepresentative maps (⟨(0 : V), x⟩ₖ : V) = (⟨(0 : V), value (znth maps 0) x⟩ₖ : V) := by
      simp [tailRepresentative, zero_def]
    rw [inv]
    refine ⟨mem_prod_iff.mpr ⟨0, zero_mem_ω, _, read.symm ▸ hz, rfl⟩, ?_⟩
    simpa only [shiftCarrierPair, kpair.π₁_kpair, kpair.π₂_kpair] using
      agrees_symm (system.agrees_with_advance zero_mem_ω hx)
  · have different : SetTheory.succ i ≠ ∅ := fun equal => not_mem_empty (equal ▸ mem_succ_self i)
    have inv : tailRepresentative maps (⟨SetTheory.succ i, x⟩ₖ : V) = (⟨i, x⟩ₖ : V) := by
      simp [tailRepresentative, different, union_successor (IsOrdinal.nat hi)]
    rw [inv]
    exact ⟨mem_prod_iff.mpr ⟨i, hi, x, hx, rfl⟩, by
      simpa only [shiftCarrierPair, kpair.π₁_kpair, kpair.π₂_kpair] using system.agrees_refl hp⟩

/-- A tail has the same bad representatives after shifting their
times. The reverse direction moves any time-zero pair to its image
before shifting back. -/
theorem CarrierSystem.tail_bad_iff {X maps tail p : V} (system : CarrierSystem X maps)
    (shifted : ∀ i ∈ (ω : V), znth tail i = znth maps (SetTheory.succ i))
    (hp : p ∈ CarrierPairs X) :
    CarrierBad X tail p ↔ CarrierBad X maps (shiftCarrierPair p) := by
  have compare (a b : V) (ha : a ∈ CarrierPairs X) (hb : b ∈ CarrierPairs X) :=
    system.tail_compare shifted (R := E) (by definability)
      (fun n hn x hx y hy => (system.compares n hn x hx y hy).2) ha hb
  constructor
  · rintro ⟨A, bounded, inA, down⟩
    obtain ⟨B, image⟩ := replacement_exists A shiftCarrierPair shiftCarrierPair_definable
    refine ⟨B, ?_, (image _).mpr ⟨p, inA, rfl⟩, ?_⟩
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := (image x).mp hx
      exact shiftCarrierPair_mem (bounded a ha)
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := (image x).mp hx
      obtain ⟨b, hb, edge⟩ := down a ha
      exact ⟨shiftCarrierPair b, (image _).mpr ⟨b, hb, rfl⟩, (compare b a (bounded b hb) (bounded a ha)).mp edge⟩
  · rintro ⟨A, bounded, inA, down⟩
    let f := tailRepresentative maps
    obtain ⟨B, image⟩ := replacement_exists A f (tailRepresentative_definable maps)
    have includes : p ∈ B := (image p).mpr ⟨shiftCarrierPair p, inA, (tailRepresentative_shift hp).symm⟩
    refine ⟨B, ?_, includes, ?_⟩
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := (image x).mp hx
      exact (system.tailRepresentative_spec (bounded a ha)).1
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := (image x).mp hx
      obtain ⟨b, hb, edge⟩ := down a ha
      obtain ⟨inB, eqB⟩ := system.tailRepresentative_spec (bounded b hb)
      obtain ⟨inA', eqA⟩ := system.tailRepresentative_spec (bounded a ha)
      have atB : CarrierCompare E X maps (shiftCarrierPair (f b)) a :=
        (system.compare_congr_left (R := E) (by definability)
          (fun i hi t ht u hu => (system.compares i hi t ht u hu).2)
          (shiftCarrierPair_mem inB) (bounded b hb) (bounded a ha) eqB).mpr edge
      have atA : CarrierCompare E X maps (shiftCarrierPair (f b)) (shiftCarrierPair (f a)) :=
        (system.mem_congr_right (shiftCarrierPair_mem inB) (shiftCarrierPair_mem inA') (bounded a ha) eqA).mpr atB
      exact ⟨f b, (image _).mpr ⟨b, hb, rfl⟩, (compare (f b) (f a) inB inA').mpr atA⟩

end OpenTuring.Theory.I0.Iteration
