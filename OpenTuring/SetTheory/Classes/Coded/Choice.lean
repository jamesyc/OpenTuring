module
public import OpenTuring.SetTheory.Classes.TransitiveClassRanks
public import OpenTuring.SetTheory.Classes.Coded.TupleSemantics
public import OpenTuring.SetTheory.Choice.OrdinalHistories
public import OpenTuring.SetTheory.Rank.CarrierHistories

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint)

namespace OpenTuring.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (At)


open OpenTuring.SetTheory.Rank (cumulativeLevel)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {base : V} [(ConstructiblePoint base)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)
local notation "Point" => ConstructiblePoint base
local notation "C" => (fun (x y : Point) => x ∈ y)

private theorem closed_history_choice (height Y r : Point) (ordered : IsOrdinal height.val)
    (closed : ∀ {A f : V}, A ⊆ height.val → f ∈ Y.val ^ A → RelativeConstructible base f)
    (ambient : OrdinalChoice.HistoryChoiceOn height.val Y.val) (populated : IsNonempty Y)
    (total : ∀ α ∈ height, ∀ f ∈ Y ^ α, ∃ x ∈ Y, At C r f x) :
    ∃ g ∈ Y ^ height, ∀ α ∈ height, ∀ x, At C g α x → At C r (g ↾ α) x := by
  have serial (α : V) (below : α ∈ height.val) (f : V) (function : f ∈ Y.val ^ α) :
      ∃ y ∈ Y.val, At E r.val f y := by
    let δ : Point := ⟨α, class_mem height.property below⟩
    let past : Point := ⟨f, closed (ordered.toIsTransitive.transitive α below) function⟩
    obtain ⟨y, inY, next⟩ := total δ below past ((class_function_iff past δ Y).mpr function)
    exact ⟨y.val, inY, (class_at_iff r past y).mp next⟩
  obtain ⟨start, member⟩ := populated.nonempty
  obtain ⟨g, function, valid⟩ := ambient r.val ⟨start.val, member⟩ serial
  let history : Point := ⟨g, closed (subset_refl _) function⟩
  have internal := (class_function_iff history height Y).mpr function
  refine ⟨history, internal, fun δ earlier x entry => (class_at_iff r _ _).mpr ?_⟩
  rw [class_restrict_val internal]
  exact valid δ.val earlier x.val ((class_at_iff history δ x).mp entry)

theorem bounded_history_choice_on (limitRank : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed limitRank)
    (carrier : RelativeConstructible base (cumulativeLevel limitRank.succ.val))
    (height Y : Point) (ordered : IsOrdinal height.val)
    (indices : height.val ⊆ cumulativeLevel limitRank.val) (values : Y.val ⊆ cumulativeLevel limitRank.val)
    (ambient : OrdinalChoice.HistoryChoiceOn height.val Y.val) :
    OrdinalChoice.HistoryChoiceOn height Y :=
  fun r populated total => closed_history_choice height Y r ordered
    (fun sub => bounded_history_in_class limitRank closed carrier (subset_trans sub indices) values) ambient populated total

/-- The same transfer allows values throughout the carrier by encoding
the membership table of the history inside the lower rank. -/
theorem carrier_history_choice (γ : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed γ)
    (carrier : RelativeConstructible base (cumulativeLevel (γ.succ : V)))
    (height Y r : Point) (ordered : IsOrdinal height.val)
    (indices : height.val ⊆ cumulativeLevel (γ : V)) (values : Y.val ⊆ cumulativeLevel (γ.succ : V))
    (ambient : OrdinalChoice.HistoryChoice height.val) (populated : IsNonempty Y)
    (total : ∀ α ∈ height, ∀ f ∈ Y ^ α, ∃ x ∈ Y, At C r f x) :
    ∃ g ∈ Y ^ height, ∀ α ∈ height, ∀ x, At C g α x → At C r (g ↾ α) x := by
  apply closed_history_choice height Y r ordered _ (ambient Y.val) populated total
  intro A f sub function
  have inCarrier : range f ⊆ cumulativeLevel (γ.succ : V) := by
    intro y found
    obtain ⟨a, edge⟩ := mem_range_iff.mp found
    exact values y (mem_of_mem_functions function edge).2
  exact carrier_histories_in_class γ closed carrier (subset_trans sub indices)
    (mem_function_of_mem_function_of_subset (mem_function_range_of_mem_function function) inCarrier)

/-- Choice on a lower power carrier is absolute down to the relative
constructible model once its generator contains the surrounding rank. -/
theorem lower_power_history_choice (limitRank : Ordinal V) (closed : OpenTuring.SetTheory.Rank.SuccClosed limitRank)
    (carrier : RelativeConstructible base (cumulativeLevel limitRank.succ.val))
    (γ δ : Ordinal Point) (γBelow : γ.val.val ∈ limitRank.val) (δBelow : δ.val.val ∈ limitRank.val)
    (ambient : OrdinalChoice.HistoryChoiceOn γ.val.val (℘ (cumulativeLevel δ.val.val))) :
    OrdinalChoice.HistoryChoiceOn γ.val (℘ (cumulativeLevel δ.val)) := by
  let d := ((TransitiveClass.ordinal_iff δ.val).mp δ.ordinal).toOrdinal
  have dLow : d < limitRank := δBelow
  have levIn : RelativeConstructible base (cumulativeLevel d.val) :=
    class_mem carrier (OpenTuring.SetTheory.Rank.level_in_level _ (dLow.trans limitRank.lt_succ))
  have ords (a : Ordinal V) (h : a ≤ d) : RelativeConstructible base a.val :=
    class_mem carrier ((OpenTuring.SetTheory.Rank.ordinal_mem_level_iff a limitRank.succ).mpr (lt_of_le_of_lt h (dLow.trans limitRank.lt_succ)))
  have level : (cumulativeLevel δ.val).val = cumulativeLevel d.val := by
    have same : δ.val = ⟨d.val,ords d le_rfl⟩ := Subtype.ext rfl
    rw [same]
    exact TransitiveClass.cumulativeLevel_val_through d levIn ords d le_rfl
  have powers : (℘ (cumulativeLevel δ.val)).val = ℘ (cumulativeLevel d.val) := by
    apply mem_ext_iff.mpr
    intro p
    rw [TransitiveClass.power_mem_iff,level,mem_power_iff]
    exact ⟨And.left,fun sub => ⟨sub,class_mem carrier ((OpenTuring.SetTheory.Rank.level_succ limitRank).symm ▸
      mem_power_iff.mpr (subset_trans sub (OpenTuring.SetTheory.Rank.cumulativeLevel_mono dLow.le)))⟩⟩
  have indices : γ.val.val ⊆ cumulativeLevel limitRank.val :=
    fun x hx => OpenTuring.SetTheory.Rank.ordinal_subset_level limitRank _ (limitRank.ordinal.toIsTransitive.transitive _ γBelow _ hx)
  have values : (℘ (cumulativeLevel δ.val)).val ⊆ cumulativeLevel limitRank.val := by
    rw [powers,← OpenTuring.SetTheory.Rank.level_succ d]
    exact OpenTuring.SetTheory.Rank.cumulativeLevel_mono (le_of_lt (closed d dLow))
  apply bounded_history_choice_on limitRank closed carrier γ.val (℘ (cumulativeLevel δ.val))
    ((TransitiveClass.ordinal_iff γ.val).mp γ.ordinal) indices values
  rw [powers]
  exact ambient

end OpenTuring.SetTheory.RelativeHierarchy
