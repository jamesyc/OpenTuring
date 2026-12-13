module
public import OpenTuring.SetTheory.Rank.StagePairing
public import OpenTuring.SetTheory.Rank.FiniteRigidity
public import OpenTuring.SetTheory.Graphs.FoundationSyntax

@[expose] public section

/-! A represented binary-elementary map fixes every internally finite level.
The induction predicate refers to its actual native graph, so internal
natural-number induction applies without an external finiteness assumption. -/
namespace OpenTuring.SetTheory.Rank.Stage
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes.FiniteGame
open OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Rank
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defined mem_cumulativeLevel cumulativeLevel_mono)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun x y : V => x∈y)

private def allF {n} (p : Formula (n+1)) : Formula n := .imp (.ex (.imp p .bot)) .bot
private theorem all_eval {n A} (R : Relation A) (p : Formula (n+1)) (v : Fin n → A) :
    (allF p).eval R v ↔ ∀ x, p.eval R (Fin.cases x v) := by classical simp [allF,Formula.eval]
private def subF {n} (x y : Fin n) : Formula n := allF (.imp (.mem 0 x.succ) (.mem 0 y.succ))
private theorem sub_eval (α : Ordinal V) {n} (x y : Fin n) (v : Fin n → Point (cumulativeLevel α.val)) :
    (subF x y).eval (relation _) v ↔ (v x).val⊆(v y).val := by
  simp only [subF,all_eval,Formula.eval,Fin.cases_zero,Fin.cases_succ,relation]
  exact ⟨fun h z hz => h ⟨z,(OpenTuring.SetTheory.Rank.level_transitive α).transitive _ (v x).property z hz⟩ hz,
    fun h z hz => h z.val hz⟩
private def emptyF : Formula 2 := allF (.imp (.mem 0 1) .bot)
private theorem empty_eval (α : Ordinal V) (x y : Point (cumulativeLevel α.val)) :
    emptyF.eval (relation _) (two x y) ↔ x.val=∅ := by
  simp only [emptyF,all_eval,Formula.eval,Fin.cases_zero,relation]
  constructor
  · intro h
    exact mem_ext_iff.mpr (fun z => ⟨fun hz => (h ⟨z,(OpenTuring.SetTheory.Rank.level_transitive α).transitive _ x.property z hz⟩ hz).elim,
      fun hz => (not_mem_empty hz).elim⟩)
  · intro same z hz; exact not_mem_empty (same ▸ hz)
private def powerF : Formula 2 := allF (andF
  (.imp (.mem 0 2) (subF 0 1)) (.imp (subF 0 1) (.mem 0 2)))
private theorem power_eval (α : Ordinal V) (x y : Point (cumulativeLevel α.val)) :
    powerF.eval (relation _) (two x y) ↔ y.val=℘ x.val := by
  simp only [powerF,all_eval,and_eval,Formula.eval,sub_eval α,
    Fin.cases_zero,relation]
  constructor
  · intro h
    apply mem_ext_iff.mpr
    intro z
    rw [mem_power_iff]
    constructor
    · intro hz; exact (h ⟨z,(OpenTuring.SetTheory.Rank.level_transitive α).transitive _ y.property z hz⟩).1 hz
    · intro hz
      obtain ⟨β,below,bound⟩ := (mem_cumulativeLevel α).mp x.property
      have inside := (mem_cumulativeLevel α).mpr ⟨β,below,subset_trans hz bound⟩
      exact (h ⟨z,inside⟩).2 hz
  · intro same z
    exact ⟨fun hz => mem_power_iff.mp (same ▸ hz),fun hz => same.symm ▸ mem_power_iff.mpr hz⟩

private theorem binary_fragment (α : Ordinal V) (f : Point (cumulativeLevel α.val) → Point (cumulativeLevel α.val))
    (binary : BinaryAgreement (relation _) f) :
    RankMapLaws f := by
  refine ⟨fun x y => binary (.mem 0 1) x y,?_,?_,?_⟩
  · intro x y h
    exact (sub_eval α 0 1 (two (f x) (f y))).mp
      ((binary (subF 0 1) x y).mp ((sub_eval α 0 1 (two x y)).mpr h))
  · intro x h
    exact (empty_eval α (f x) (f x)).mp ((binary emptyF x x).mp ((empty_eval α x x).mpr h))
  · intro x y h
    exact (power_eval α (f x) (f y)).mp ((binary powerF x y).mp ((power_eval α x y).mpr h))

theorem binary_no_finite_level (α : Ordinal V) (g : V)
    (f : Point (cumulativeLevel α.val) → Point (cumulativeLevel α.val))
    (graph : ∀ x y, ⟨x.val,y.val⟩ₖ ∈ g ↔ y=f x)
    (binary : BinaryAgreement (relation _) f) (moved : ∃ x, f x≠x) : α.val∉(ω : V) := by
  intro finite
  have laws := binary_fragment α f binary
  have fixed (x : Point (cumulativeLevel α.val)) : ⟨x.val,x.val⟩ₖ ∈ g ↔ f x=x :=
    (graph x x).trans eq_comm
  have defined : ℒₛₑₜ-predicate[V] (fun x => ⟨x,x⟩ₖ ∈ g) := by definability
  have identity := laws.identity_of_finite α rfl defined fixed finite
  obtain ⟨x,changed⟩ := moved
  exact changed (identity x)

noncomputable def pairing_of_binary (α : Ordinal V) (g : V)
    (f : Point (cumulativeLevel α.val) → Point (cumulativeLevel α.val))
    (graph : ∀ x y, ⟨x.val,y.val⟩ₖ ∈ g ↔ y=f x)
    (binary : BinaryAgreement (relation _) f) (moved : ∃ x, f x≠x) :
    PairCoding (relation (cumulativeLevel α.val)) :=
  infinite_pairing α (le_of_not_gt (binary_no_finite_level α g f graph binary moved))

end OpenTuring.SetTheory.Rank.Stage
