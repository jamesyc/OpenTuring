module
public import OpenTuring.SetTheory.Classes.Coded.Sequences
public import OpenTuring.SetTheory.Recursion.FoundationSequences

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
namespace OpenTuring.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.FormulaWords (tupleUniverse mem_tupleUniverse)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "Point" => Subtype P

omit [Nonempty Point] [Point↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem graph_components {g x y : V} (known : P g) (entry : (⟨x, y⟩ₖ : V) ∈ g) : P x ∧ P y := by
  have pair := TransitiveClass.mem known entry
  have ends := TransitiveClass.mem pair (show ({x, y} : V) ∈ ⟨x, y⟩ₖ by simp [kpair])
  exact ⟨TransitiveClass.mem ends (by simp), TransitiveClass.mem ends (by simp)⟩

theorem class_domain_val (g : Point) : (domain g).val = domain g.val := by
  apply mem_ext_iff.mpr
  intro x
  rw [mem_domain_iff]
  constructor
  · intro found
    let p : Point := ⟨x, TransitiveClass.mem (domain g).property found⟩
    obtain ⟨y, entry⟩ := mem_domain_iff.mp (show p ∈ domain g from found)
    exact ⟨y.val, (class_entry_iff g p y).mp entry⟩
  · rintro ⟨y, entry⟩
    obtain ⟨hx, hy⟩ := graph_components g.property entry
    exact mem_domain_of_kpair_mem ((class_entry_iff g ⟨x, hx⟩ ⟨y, hy⟩).mpr entry)

theorem class_range_val (g : Point) : (range g).val = range g.val := by
  apply mem_ext_iff.mpr
  intro y
  rw [mem_range_iff]
  constructor
  · intro found
    let p : Point := ⟨y, TransitiveClass.mem (range g).property found⟩
    obtain ⟨x, entry⟩ := mem_range_iff.mp (show p ∈ range g from found)
    exact ⟨x.val, (class_entry_iff g x p).mp entry⟩
  · rintro ⟨x, entry⟩
    obtain ⟨hx, hy⟩ := graph_components g.property entry
    exact mem_range_of_kpair_mem ((class_entry_iff g ⟨x, hx⟩ ⟨y, hy⟩).mpr entry)

theorem class_seq_iff (g : Point) : Seq g ↔ Seq g.val := by
  simp only [Seq.seq_iff, isFunction_iff, class_function_iff, class_range_val, class_domain_val, TransitiveClass.ordinal_iff]

theorem class_length_val {g : Point} (seq : Seq g) : (lh g).val = lh g.val := by
  rw [← seq.domain_eq, ← ((class_seq_iff g).mp seq).domain_eq, class_domain_val]

theorem class_nth_val {g i : Point} (seq : Seq g) (inside : i ∈ lh g) : (znth g i).val = znth g.val i.val :=
  (((class_seq_iff g).mp seq).znth_eq_of_mem ((class_entry_iff g i (znth g i)).mp (seq.znth inside))).symm

theorem class_lh_val (g : Point) : (lh g).val = lh g.val := by
  by_cases seq : Seq g
  · exact class_length_val seq
  · rw [lh_prop_of_not_seq seq, lh_prop_of_not_seq (fun h => seq ((class_seq_iff g).mpr h))]
    exact TransitiveClass.ofNat_val 0

theorem class_znth_val (g i : Point) : (znth g i).val = znth g.val i.val := by
  by_cases seq : Seq g
  · by_cases inside : i ∈ lh g
    · exact class_nth_val seq inside
    · have outside : i.val ∉ lh g.val := fun h => inside
        (show i.val ∈ (lh g).val from (class_lh_val g).symm ▸ h)
      rw [znth_prop_not (Or.inr inside), znth_prop_not (Or.inr outside)]
      exact TransitiveClass.ofNat_val 0
  · rw [znth_prop_not (Or.inl seq), znth_prop_not (Or.inl (fun h => seq ((class_seq_iff g).mpr h)))]
    exact TransitiveClass.ofNat_val 0

theorem class_seqCons_val (g a : Point) : (g ⁀' a).val = g.val ⁀' a.val := by
  simp only [seqCons, TransitiveClass.insert_val, class_kpair_val, class_lh_val]

/-- Every internally finite history of class members belongs to the
class. Induction is in the ambient model, so it includes nonstandard lengths. -/
private theorem finite_history_in_subclass (Y : Point) : ∀ n ∈ (ω : V), ∀ f ∈ Y.val ^ n, P f := by
  let Q (n : V) := ∀ f ∈ Y.val ^ n, P f
  have defined : ℒₛₑₜ-predicate[V] Q := by
    have membership := TransitiveClass.defined (P := P)
    unfold Q
    definability
  apply naturalNumber_induction Q defined
  · intro f fn
    have empty : f = ∅ := subset_antisymm (by
      simpa only [zero_def, empty_prod] using subset_prod_of_mem_function fn) (empty_subset _)
    exact empty.symm ▸ (TransitiveClass.empty_val (P := P)) ▸ (∅ : Point).property
  · intro n hn earlier f fn
    letI : IsOrdinal n := IsOrdinal.of_mem hn
    have seq : Seq f := ⟨IsFunction.of_mem fn, SetTheory.succ n, domain_eq_of_mem_function fn, inferInstance⟩
    have length : lh f = SetTheory.succ n := seq.lh_eq_of (domain_eq_of_mem_function fn)
    have before : n ⊆ lh f := by rw [length]; exact fun _ hi => mem_succ_iff.mpr (.inr hi)
    let g := f ↾ n
    have gSeq : Seq g := seq.restrict before
    have gLen : lh g = n := seq.lh_restrict before
    have images : range g ⊆ Y.val := by
      intro y hy
      obtain ⟨i, edge⟩ := mem_range_iff.mp hy
      exact (mem_of_mem_functions fn (kpair_mem_restrict_iff.mp edge).1).2
    let hist : Point := ⟨g, earlier g (gLen ▸ OpenTuring.SetTheory.Recursion.seq_function_into gSeq images)⟩
    have edge := seq.znth (length.symm ▸ mem_succ_self n)
    let next : Point := ⟨znth f n, TransitiveClass.mem Y.property (mem_of_mem_functions fn edge).2⟩
    have read : (hist ⁀' next).val = f := by
      rw [class_seqCons_val]
      change g ⁀' znth f n = f
      apply (gSeq.seqCons _).eq_of_eq_of_subset seq (by rw [gSeq.lh_seqCons, gLen, length])
      intro p hp
      change p ∈ insert (⟨lh g, znth f n⟩ₖ : V) g at hp
      rcases mem_insert.mp hp with rfl | present
      · exact gLen.symm ▸ edge
      · exact (mem_restrict_iff.mp present).1
    exact read ▸ (hist ⁀' next).property

theorem tuple_in_class (S : Point) {t : V} (inside : t ∈ tupleUniverse S.val) : P t := by
  obtain ⟨seq, finite, bounded⟩ := (mem_tupleUniverse S.val t).mp inside
  exact finite_history_in_subclass S (lh t) finite t (OpenTuring.SetTheory.Recursion.seq_function_into seq bounded)

variable [TransitiveClass.ContainsOmega P]

theorem class_tuple_iff (S t : Point) : t ∈ tupleUniverse S ↔ t.val ∈ tupleUniverse S.val := by
  have absoluteOmega := TransitiveClass.omega_val (TransitiveClass.ContainsOmega.omega_mem (P := P))
  rw [mem_tupleUniverse, mem_tupleUniverse]
  constructor
  · rintro ⟨seq, finite, bounds⟩
    have ambient := (class_seq_iff t).mp seq
    have finiteVal : (lh t).val ∈ (ω : V) := by simpa only [absoluteOmega] using (show (lh t).val ∈ (ω : Point).val from finite)
    exact ⟨ambient, class_length_val seq ▸ finiteVal,
      class_range_val t ▸ (TransitiveClass.subset_iff (range t) S).mp bounds⟩
  · rintro ⟨seq, finite, bounds⟩
    have internal := (class_seq_iff t).mpr seq
    refine ⟨internal, ?_, (TransitiveClass.subset_iff (range t) S).mpr ((class_range_val t).symm ▸ bounds)⟩
    change (lh t).val ∈ (ω : Point).val
    rw [class_length_val internal, absoluteOmega]
    exact finite

end OpenTuring.SetTheory.RelativeHierarchy
