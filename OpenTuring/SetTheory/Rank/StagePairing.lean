module
public import OpenTuring.SetTheory.Rank.StageDefinability

@[expose] public section

/-! Concrete ordinal layers instantiate definable rank-preserving pairing.
All finite and infinite indices are ordinals of the native ZF model. -/
namespace OpenTuring.SetTheory.Rank.Stage
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes.FiniteGame
open OpenTuring.SetTheory.Rank
open OpenTuring.SetTheory.Rank (cumulativeLevel mem_cumulativeLevel cumulativeLevel_mono)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
abbrev FiniteIndex (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] := {n : V // n∈(ω : V)}
def finiteOrdinal (n : FiniteIndex V) : Ordinal V := (IsOrdinal.of_mem n.property).toOrdinal
abbrev InfiniteIndex (α : Ordinal V) := {β : Ordinal V // Ordinal.ω≤β ∧ β≤α}

theorem collect_below (α β : Ordinal V) (below : β<α)
    (p : Point (cumulativeLevel α.val) → Prop) (defined : OrdinalShift.Definable (relation _) p)
    (bound : ∀ x, p x → x.val∈cumulativeLevel β.val) : OrdinalShift.Collects (relation _) p := by
  obtain ⟨P,defP,reads⟩ := predicate_extension defined
  obtain ⟨B,spec⟩ := separation_exists (cumulativeLevel β.val) P defP
  have inside : B∈cumulativeLevel α.val :=
    (mem_cumulativeLevel α).mpr ⟨β.val,below,fun z hz => ((spec z).mp hz).1⟩
  refine ⟨⟨B,inside⟩,fun x => ?_⟩
  change x.val∈B ↔ p x
  rw [spec,reads]
  exact and_iff_right_of_imp (bound x)

private theorem two_bounds (β : Ordinal V) {x y : V}
    (hx : x∈cumulativeLevel β.val) (hy : y∈cumulativeLevel β.val) :
    ∃ γ : Ordinal V, γ<β ∧ x⊆cumulativeLevel γ.val ∧ y⊆cumulativeLevel γ.val := by
  obtain ⟨a,ha,ax⟩ := (mem_cumulativeLevel β).mp hx
  obtain ⟨b,hb,by'⟩ := (mem_cumulativeLevel β).mp hy
  let A := (IsOrdinal.of_mem ha).toOrdinal
  let B := (IsOrdinal.of_mem hb).toOrdinal
  rcases le_total A B with h|h
  · exact ⟨B,hb,fun z hz => cumulativeLevel_mono h z (ax z hz),by'⟩
  · exact ⟨A,ha,ax,fun z hz => cumulativeLevel_mono h z (by' z hz)⟩

noncomputable def nativeLayers (α : Ordinal V) (infinite : Ordinal.ω≤α) :
    OrdinalShift.Layers (relation (cumulativeLevel α.val)) (FiniteIndex V) (InfiniteIndex α) where
  finite n x := x.val∈cumulativeLevel n.val
  infinite β x := x.val∈cumulativeLevel β.val.val
  first := ⟨0,zero_mem_ω⟩
  next n := ⟨SetTheory.succ n.val,ω_succ_closed n.property⟩
  top := ⟨α,infinite,le_rfl⟩
  whole x := x.property
  earlier β γ := β.val<γ.val
  trans n x hx t ht := (OpenTuring.SetTheory.Rank.level_transitive (finiteOrdinal n)).transitive x.val hx t.val ht
  power n x := by
    change x.val∈cumulativeLevel (finiteOrdinal n).succ.val ↔ _
    rw [OpenTuring.SetTheory.Rank.level_succ (finiteOrdinal n),mem_power_iff]
    exact ⟨fun h t ht => h t.val ht,fun h z hz => h ⟨z,(OpenTuring.SetTheory.Rank.level_transitive α).transitive _ x.property z hz⟩ hz⟩
  included β n x hx := cumulativeLevel_mono
    (le_trans (le_of_lt (show finiteOrdinal n < Ordinal.ω from n.property)) β.property.1) x.val hx
  bound β x y hx hy := by
    obtain ⟨γ,below,left,right⟩ := two_bounds β.val hx hy
    by_cases finite : γ<Ordinal.ω
    · exact .inl ⟨⟨γ.val,finite⟩,fun t ht => ht.elim (left t.val) (right t.val)⟩
    · exact .inr ⟨⟨γ,le_of_not_gt finite,le_trans (le_of_lt below) β.property.2⟩,below,
        fun t ht => ht.elim (left t.val) (right t.val)⟩
  absorb {i j} below x bounded :=
    (mem_cumulativeLevel i.val).mpr ⟨j.val.val,below,
      fun z hz => bounded ⟨z,(OpenTuring.SetTheory.Rank.level_transitive α).transitive _ x.property z hz⟩ hz⟩
  collectFinite n p defined bounded := collect_below α (finiteOrdinal n)
    (lt_of_lt_of_le (show finiteOrdinal n < Ordinal.ω from n.property) infinite) p defined bounded
  collectEarlier β below p defined bounded := collect_below α β.val below p defined bounded

theorem native_regular (α : Ordinal V) : OrdinalShift.Regular (relation (cumulativeLevel α.val)) := by
  intro s nonempty
  have : IsNonempty s.val := by obtain ⟨t,ht⟩ := nonempty; exact ⟨t.val,ht⟩
  obtain ⟨t,ht,least⟩ := foundation s.val
  exact ⟨⟨t,(OpenTuring.SetTheory.Rank.level_transitive α).transitive _ s.property t ht⟩,ht,fun u hu h => least u.val h hu⟩

theorem native_extensional (α : Ordinal V) : Extensional (relation (cumulativeLevel α.val)) := by
  intro x y same
  apply Subtype.ext
  apply mem_ext_iff.mpr
  intro z
  exact ⟨fun hz => (same ⟨z,(OpenTuring.SetTheory.Rank.level_transitive α).transitive _ x.property z hz⟩).mp hz,
    fun hz => (same ⟨z,(OpenTuring.SetTheory.Rank.level_transitive α).transitive _ y.property z hz⟩).mpr hz⟩

private theorem finite_union (x : V) : x∈cumulativeLevel (ω : V) ↔
    ∃ n : FiniteIndex V, x∈cumulativeLevel n.val := by
  constructor
  · intro hx
    obtain ⟨n,hn,sub⟩ := (mem_cumulativeLevel (Ordinal.ω : Ordinal V)).mp hx
    refine ⟨⟨SetTheory.succ n,ω_succ_closed hn⟩,?_⟩
    exact (mem_cumulativeLevel (finiteOrdinal ⟨n,hn⟩).succ).mpr ⟨n,mem_succ_self n,sub⟩
  · rintro ⟨n,hn⟩
    exact cumulativeLevel_mono (le_of_lt (show finiteOrdinal n < Ordinal.ω from n.property)) x hn

theorem native_finite_definable (α : Ordinal V) (infinite : Ordinal.ω≤α) :
    OrdinalShift.Definable (relation (cumulativeLevel α.val))
      (fun x => ∃ n : FiniteIndex V, (nativeLayers α infinite).finite n x) := by
  apply OrdinalShift.definable_whole_or_set
  rcases lt_or_eq_of_le infinite with below|same
  · let p : Point (cumulativeLevel α.val) := ⟨cumulativeLevel (ω : V),
      (mem_cumulativeLevel α).mpr ⟨ω,below,subset_refl _⟩⟩
    exact .inr ⟨p,fun t => (finite_union t.val).symm⟩
  · apply Or.inl
    intro t
    apply (finite_union t.val).mp
    exact congrArg (fun β : Ordinal V => t.val∈cumulativeLevel β.val) same.symm ▸ t.property

noncomputable def infinite_pairing (α : Ordinal V) (infinite : Ordinal.ω≤α) :
    PairCoding (relation (cumulativeLevel α.val)) :=
  OrdinalShift.stagePairing (nativeLayers α infinite) (native_regular α)
    (native_finite_definable α infinite) (native_extensional α)

end OpenTuring.SetTheory.Rank.Stage
