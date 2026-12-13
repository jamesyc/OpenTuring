module
public import OpenTuring.SetTheory.Classes.RelativeConstructibleModel
public import OpenTuring.SetTheory.Coding.SetAssignments
public import OpenTuring.SetTheory.Rank.CodedLevels
public import OpenTuring.SetTheory.Graphs.FunctionFamilies

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem)

open OpenTuring.SetTheory.Coding.FormulaWords

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
namespace OpenTuring.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory


open OpenTuring.SetTheory.Rank (cumulativeLevel mem_cumulativeLevel cumulativeLevel_mono)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem pair_at_limit (limitRank : Ordinal V) (closed : ∀ β < limitRank, β.succ < limitRank) {x y : V}
    (xIn : x ∈ cumulativeLevel (limitRank : V)) (yIn : y ∈ cumulativeLevel (limitRank : V)) :
    (⟨x, y⟩ₖ : V) ∈ cumulativeLevel (limitRank : V) := by
  obtain ⟨a, lowA, subX⟩ := (mem_cumulativeLevel limitRank).mp xIn
  obtain ⟨b, lowB, subY⟩ := (mem_cumulativeLevel limitRank).mp yIn
  let α := (IsOrdinal.of_mem lowA).toOrdinal
  let β := (IsOrdinal.of_mem lowB).toOrdinal
  let γ := max α β
  have small : γ < limitRank := max_lt_iff.mpr ⟨lowA, lowB⟩
  have xHere : x ∈ cumulativeLevel (γ.succ : V) := by
    rw [OpenTuring.SetTheory.Rank.level_succ, mem_power_iff]
    exact subset_trans subX (cumulativeLevel_mono (le_max_left α β))
  have yHere : y ∈ cumulativeLevel (γ.succ : V) := by
    rw [OpenTuring.SetTheory.Rank.level_succ, mem_power_iff]
    exact subset_trans subY (cumulativeLevel_mono (le_max_right α β))
  have both : ({x, y} : V) ∈ cumulativeLevel (γ.succ.succ : V) := by
    rw [OpenTuring.SetTheory.Rank.level_succ, mem_power_iff]
    intro z hz
    rcases mem_insert.mp hz with rfl | same
    · exact xHere
    · exact (mem_singleton_iff.mp same).symm ▸ yHere
  have one : ({x} : V) ∈ cumulativeLevel (γ.succ.succ : V) := by
    rw [OpenTuring.SetTheory.Rank.level_succ, mem_power_iff]
    exact fun z hz => (mem_singleton_iff.mp hz).symm ▸ xHere
  have higher : (⟨x, y⟩ₖ : V) ∈ cumulativeLevel (γ.succ.succ.succ : V) := by
    rw [OpenTuring.SetTheory.Rank.level_succ, mem_power_iff, kpair]
    intro z hz
    rcases mem_insert.mp hz with rfl | same
    · exact one
    · exact (mem_singleton_iff.mp same).symm ▸ both
  exact cumulativeLevel_mono (le_of_lt (closed _ (closed _ (closed _ small)))) _ higher

/-- A class containing the successor of a limit rank contains every
ambient history whose indices and values are in that limit rank. -/
theorem bounded_history_in_class {base A Y f : V} (limitRank : Ordinal V) (closed : ∀ β < limitRank, β.succ < limitRank)
    (carrier : RelativeConstructible base (cumulativeLevel (limitRank.succ : V)))
    (indices : A ⊆ cumulativeLevel (limitRank : V)) (values : Y ⊆ cumulativeLevel (limitRank : V))
    (function : f ∈ Y ^ A) : RelativeConstructible base f := by
  apply class_mem carrier
  rw [OpenTuring.SetTheory.Rank.level_succ, mem_power_iff]
  intro p inside
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function function p inside)
  exact pair_at_limit limitRank closed (indices x hx) (values y hy)

/-- Both components of an entry in a constructible graph are constructible. -/
theorem graph_components_in_class {base f x y : V} (known : RelativeConstructible base f)
    (entry : (⟨x, y⟩ₖ : V) ∈ f) : RelativeConstructible base x ∧ RelativeConstructible base y := by
  have pair := class_mem known entry
  have ends := class_mem pair (show ({x, y} : V) ∈ ⟨x, y⟩ₖ by simp [kpair])
  exact ⟨class_mem ends (by simp), class_mem ends (by simp)⟩

section Absolute

variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem pair_val (x y : Subtype P) : ({x, y} : Subtype P).val = {x.val, y.val} := by
  change (insert x {y} : Subtype P).val = insert x.val {y.val}
  rw [TransitiveClass.insert_val, TransitiveClass.singleton_val]

theorem class_kpair_val (x y : Subtype P) : (⟨x, y⟩ₖ : Subtype P).val = ⟨x.val, y.val⟩ₖ := by
  simp only [kpair, pair_val, TransitiveClass.singleton_val]

private theorem product_iff (p A Y : Subtype P) : p ∈ A ×ˢ Y ↔ p.val ∈ A.val ×ˢ Y.val := by
  rw [mem_prod_iff, mem_prod_iff]
  constructor
  · rintro ⟨x, hx, y, hy, eq⟩
    exact ⟨x.val, hx, y.val, hy, (congrArg Subtype.val eq).trans (class_kpair_val x y)⟩
  · rintro ⟨x, hx, y, hy, eq⟩
    let a : Subtype P := ⟨x, TransitiveClass.mem A.property hx⟩
    let b : Subtype P := ⟨y, TransitiveClass.mem Y.property hy⟩
    exact ⟨a, hx, b, hy, Subtype.ext (eq.trans (class_kpair_val a b).symm)⟩

theorem class_product_val (A Y : Subtype P) : (A ×ˢ Y).val = A.val ×ˢ Y.val := by
  apply mem_ext_iff.mpr
  intro p
  constructor
  · intro inside
    let q : Subtype P := ⟨p, TransitiveClass.mem (A ×ˢ Y).property inside⟩
    exact (product_iff q A Y).mp inside
  · rintro h
    obtain ⟨a, ha, y, hy, rfl⟩ := mem_prod_iff.mp h
    let left : Subtype P := ⟨a, TransitiveClass.mem A.property ha⟩
    let right : Subtype P := ⟨y, TransitiveClass.mem Y.property hy⟩
    have edge : (⟨left, right⟩ₖ : Subtype P) ∈ A ×ˢ Y :=
      mem_prod_iff.mpr ⟨left, ha, right, hy, rfl⟩
    change (⟨left, right⟩ₖ : Subtype P).val ∈ (A ×ˢ Y).val at edge
    rwa [class_kpair_val] at edge

theorem class_entry_iff (g x y : Subtype P) :
    (⟨x, y⟩ₖ : Subtype P) ∈ g ↔ (⟨x.val, y.val⟩ₖ : V) ∈ g.val := by
  change ((⟨x, y⟩ₖ : Subtype P).val ∈ g.val) ↔ _
  rw [class_kpair_val]

theorem class_at_iff (g x y : Subtype P) :
    OpenTuring.SetTheory.Coding.AssignmentCode.At (fun a b : Subtype P => a ∈ b) g x y ↔
      OpenTuring.SetTheory.Coding.AssignmentCode.At (fun a b : V => a ∈ b) g.val x.val y.val :=
  (OpenTuring.SetTheory.Coding.SetAssignments.at_iff_mem_kpair g x y).trans
    ((class_entry_iff g x y).trans (OpenTuring.SetTheory.Coding.SetAssignments.at_iff_mem_kpair g.val x.val y.val).symm)

theorem class_function_iff (g A Y : Subtype P) : g ∈ Y ^ A ↔ g.val ∈ Y.val ^ A.val := by
  constructor
  · intro h
    apply mem_function.intro
    · intro p hp
      let pt : Subtype P := ⟨p, TransitiveClass.mem g.property hp⟩
      exact (product_iff pt A Y).mp (subset_prod_of_mem_function h pt hp)
    · intro x hx
      let pt : Subtype P := ⟨x, TransitiveClass.mem A.property hx⟩
      obtain ⟨y, entry, unique⟩ := exists_unique_of_mem_function h pt hx
      refine ⟨y.val, (class_entry_iff g pt y).mp entry, fun z hz => ?_⟩
      let pair : Subtype P := ⟨⟨x, z⟩ₖ, TransitiveClass.mem g.property hz⟩
      have product := (product_iff pair A Y).mp (subset_prod_of_mem_function h pair hz)
      have hzY : z ∈ Y.val := (show x ∈ A.val ∧ z ∈ Y.val by simpa [pair] using product).2
      let value : Subtype P := ⟨z, TransitiveClass.mem Y.property hzY⟩
      exact congrArg Subtype.val (unique value ((class_entry_iff g pt value).mpr hz))
  · intro h
    apply mem_function.intro
    · exact fun p hp => (product_iff p A Y).mpr (subset_prod_of_mem_function h p.val hp)
    · intro x hx
      obtain ⟨y, yIn, atY⟩ := exists_of_mem_function h x.val hx
      let pt : Subtype P := ⟨y, TransitiveClass.mem Y.property yIn⟩
      refine ⟨pt, (class_entry_iff g x pt).mpr atY, fun z hit => ?_⟩
      exact Subtype.ext ((exists_unique_of_mem_function h x.val hx).unique ((class_entry_iff g x z).mp hit) atY)

theorem class_restrict_val {g A Y : Subtype P} (function : g ∈ Y ^ A)
    (D : Subtype P) : (g ↾ D).val = g.val ↾ D.val := by
  apply mem_ext_iff.mpr
  intro p
  constructor
  · intro inside
    let pt : Subtype P := ⟨p, TransitiveClass.mem (g ↾ D).property inside⟩
    obtain ⟨entry, x, xIn, y, eq⟩ := mem_restrict_iff.mp (show pt ∈ g ↾ D from inside)
    have same : p = (⟨x.val, y.val⟩ₖ : V) := (congrArg Subtype.val eq).trans (class_kpair_val x y)
    exact same.symm ▸ kpair_mem_restrict_iff.mpr ⟨(class_entry_iff g x y).mp (eq ▸ entry), xIn⟩
  · intro inside
    obtain ⟨entry, x, xIn, y, rfl⟩ := mem_restrict_iff.mp inside
    have yIn := (mem_of_mem_functions ((class_function_iff g A Y).mp function) entry).2
    let a : Subtype P := ⟨x, TransitiveClass.mem D.property xIn⟩
    let b : Subtype P := ⟨y, TransitiveClass.mem Y.property yIn⟩
    exact (class_entry_iff (g ↾ D) a b).mp (kpair_mem_restrict_iff.mpr ⟨(class_entry_iff g a b).mpr entry, xIn⟩)

end Absolute

end OpenTuring.SetTheory.RelativeHierarchy
