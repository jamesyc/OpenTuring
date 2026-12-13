module
public import OpenTuring.SetTheory.Coding.SetSequencePrepend

/-! Internal finiteness by closure under adjoining one element. The induction
principle uses Separation in the model; it applies to its nonstandard finite
sets without an external enumeration or a cardinality certificate. -/
@[expose] public section
namespace OpenTuring.SetTheory.FiniteSets
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def FiniteSet (A : V) : Prop :=
  ∀ F : V, (0 : V) ∈ F → (∀ s ∈ F, ∀ x ∈ A, Insert.insert x s ∈ F) → A ∈ F

@[definability] instance finite_defined : ℒₛₑₜ-predicate (FiniteSet (V := V)) := by
  unfold FiniteSet
  definability

theorem induction {A : V} (finite : FiniteSet A) (P : V → Prop)
    (defined : ℒₛₑₜ-predicate P) (base : P 0)
    (step : ∀ s, s ⊆ A → P s → ∀ x ∈ A, P (Insert.insert x s)) : P A := by
  let F := sep (℘ A) P defined
  have start : (0 : V) ∈ F := mem_sep_iff.mpr ⟨mem_power_iff.mpr (by
    intro z hz; exact (not_mem_empty hz).elim), base⟩
  have closed : ∀ s ∈ F, ∀ x ∈ A, Insert.insert x s ∈ F := by
    intro s hs x hx
    obtain ⟨bound, good⟩ := mem_sep_iff.mp hs
    have sub := mem_power_iff.mp bound
    apply mem_sep_iff.mpr
    refine ⟨mem_power_iff.mpr ?_, step s sub good x hx⟩
    intro z hz
    rcases mem_insert.mp hz with rfl | old
    · exact hx
    · exact sub z old
  exact (mem_sep_iff.mp (finite F start closed)).2

theorem FiniteSet.zero : FiniteSet (0 : V) := fun _ start _ => start

theorem FiniteSet.insert {A : V} (finite : FiniteSet A) (x : V) : FiniteSet (Insert.insert x A) := by
  intro F start closed
  have old : A ∈ F := finite F start (fun s hs y hy => closed s hs y (mem_insert.mpr (.inr hy)))
  exact closed A old x (mem_insert.mpr (.inl rfl))

theorem FiniteSet.singleton (x : V) : FiniteSet ({x} : V) := by
  have shape : Insert.insert x (0 : V) = ({x} : V) := mem_ext_iff.mpr (fun z => by simp [zero_def])
  exact shape ▸ (FiniteSet.zero (V := V)).insert x

theorem FiniteSet.union {A B : V} (left : FiniteSet A) (right : FiniteSet B) : FiniteSet (A ∪ B) := by
  apply induction left (fun s => FiniteSet (s ∪ B)) (by definability)
  · simpa only [zero_def, empty_union] using right
  · intro s _ previous x _
    have shape : Insert.insert x s ∪ B = Insert.insert x (s ∪ B) :=
      mem_ext_iff.mpr (fun z => by simp only [mem_union_iff, mem_insert]; tauto)
    rw [shape]
    exact previous.insert x

theorem FiniteSet.image {A : V} (finite : FiniteSet A) (f : V → V)
    (defined : ℒₛₑₜ-function₁[V] f) : FiniteSet (repl f defined A) := by
  let : ℒₛₑₜ-function₁[V] f := defined
  apply induction finite (fun s => FiniteSet (repl f defined s)) (by definability)
  · have shape : repl f defined (0 : V) = 0 := mem_ext_iff.mpr (fun z => by simp [zero_def])
    rw [shape]
    exact FiniteSet.zero
  · intro s _ previous x _
    have shape : repl f defined (Insert.insert x s) = Insert.insert (f x) (repl f defined s) := by
      apply mem_ext_iff.mpr
      intro z
      simp only [repl_spec, mem_insert]
      constructor
      · rintro ⟨y, rfl | hy, eq⟩
        · exact .inl eq
        · exact .inr ⟨y, hy, eq⟩
      · rintro (eq | ⟨y, hy, eq⟩)
        · exact ⟨x, .inl rfl, eq⟩
        · exact ⟨y, .inr hy, eq⟩
    rw [shape]
    exact previous.insert (f x)

theorem FiniteSet.inter {A : V} (finite : FiniteSet A) (B : V) : FiniteSet (A ∩ B) := by
  classical
  apply induction finite (fun s => FiniteSet (s ∩ B)) (by definability)
  · simpa only [zero_def, empty_inter] using (FiniteSet.zero (V := V))
  · intro s _ previous x _
    by_cases hx : x ∈ B
    · have shape : Insert.insert x s ∩ B = Insert.insert x (s ∩ B) := by
        apply mem_ext_iff.mpr
        intro z
        simp only [mem_inter_iff, mem_insert]
        constructor
        · rintro ⟨rfl | old, hz⟩
          · exact .inl rfl
          · exact .inr ⟨old, hz⟩
        · rintro (rfl | ⟨old, hz⟩)
          · exact ⟨.inl rfl, hx⟩
          · exact ⟨.inr old, hz⟩
      rw [shape]
      exact previous.insert x
    · have shape : Insert.insert x s ∩ B = s ∩ B := by
        apply mem_ext_iff.mpr
        intro z
        simp only [mem_inter_iff, mem_insert]
        constructor
        · rintro ⟨rfl | old, hz⟩
          · exact (hx hz).elim
          · exact ⟨old, hz⟩
        · exact fun ⟨old, hz⟩ => ⟨.inr old, hz⟩
      exact shape.symm ▸ previous

theorem FiniteSet.subset {A B : V} (finite : FiniteSet A) (sub : B ⊆ A) : FiniteSet B := by
  have shape : A ∩ B = B := mem_ext_iff.mpr (fun z => by
    rw [mem_inter_iff]; exact ⟨And.right, fun hz => ⟨sub z hz, hz⟩⟩)
  exact shape ▸ finite.inter B

private theorem power_insert (x A : V) (defined : ℒₛₑₜ-function₁[V] (Insert.insert x)) :
    ℘ (Insert.insert x A) = ℘ A ∪ repl (Insert.insert x) defined (℘ A) := by
  classical
  apply mem_ext_iff.mpr
  intro s
  rw [mem_power_iff, mem_union_iff, mem_power_iff, repl_spec]
  constructor
  · intro sub
    by_cases hx : x ∈ s
    · right
      refine ⟨s ∩ A, mem_power_iff.mpr (fun z hz => (mem_inter_iff.mp hz).2), ?_⟩
      apply mem_ext_iff.mpr
      intro z
      rw [mem_insert, mem_inter_iff]
      constructor
      · intro hz
        rcases mem_insert.mp (sub z hz) with eq | old
        · exact .inl eq
        · exact .inr ⟨hz, old⟩
      · rintro (rfl | old)
        · exact hx
        · exact old.1
    · left
      intro z hz
      rcases mem_insert.mp (sub z hz) with rfl | old
      · exact (hx hz).elim
      · exact old
  · rintro (sub | ⟨t, ht, rfl⟩) z hz
    · exact mem_insert.mpr (.inr (sub z hz))
    · rcases mem_insert.mp hz with rfl | old
      · exact mem_insert.mpr (.inl rfl)
      · exact mem_insert.mpr (.inr (mem_power_iff.mp ht z old))

theorem FiniteSet.power {A : V} (finite : FiniteSet A) : FiniteSet (℘ A) := by
  apply induction finite (fun s => FiniteSet (℘ s)) (by definability)
  · simpa only [zero_def, power_empty] using FiniteSet.singleton (∅ : V)
  · intro s _ previous x _
    have defined : ℒₛₑₜ-function₁[V] (Insert.insert x) := by definability
    rw [power_insert x s defined]
    exact previous.union (previous.image (Insert.insert x) defined)

theorem FiniteSet.product {A B : V} (left : FiniteSet A) (right : FiniteSet B) :
    FiniteSet (A ×ˢ B) :=
  ((left.union right).power.power).subset sep_subset

theorem finite_nat {n : V} (natural : n ∈ (ω : V)) : FiniteSet n := by
  apply naturalNumber_induction FiniteSet finite_defined FiniteSet.zero _ n natural
  intro k _ previous
  exact previous.insert k

theorem finite_range {s : V} (sequence : Seq s) (short : lh s ∈ (ω : V)) : FiniteSet (range s) := by
  have defined : ℒₛₑₜ-function₁[V] (znth s) := by definability
  have shape : range s = repl (znth s) defined (lh s) := by
    apply mem_ext_iff.mpr
    intro z
    rw [mem_range_iff, repl_spec]
    constructor
    · rintro ⟨i, entry⟩
      exact ⟨i, sequence.lt_lh_of_mem entry, (sequence.znth_eq_of_mem entry).symm⟩
    · rintro ⟨i, inside, rfl⟩
      exact ⟨i, sequence.znth inside⟩
  rw [shape]
  exact (finite_nat short).image _ defined

end OpenTuring.SetTheory.FiniteSets
