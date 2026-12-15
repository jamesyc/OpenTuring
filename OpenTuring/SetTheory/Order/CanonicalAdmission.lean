module
public import OpenTuring.SetTheory.Order.ClosedLadders
public import OpenTuring.SetTheory.Order.CanonicalIndexTables

/-! A uniform admission bound for canonical index tables. Its value at an
ordinal uses only the next fixed ladder level and the represented cutoff;
it does not depend on a subsequently chosen tower height or coloring. -/
@[expose] public section
namespace OpenTuring.SetTheory.Order.CanonicalAdmission
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order)

noncomputable def indexBound (level : V) : V :=
  order.subsetPredecessorBound (ladder.level (succ level))

theorem indexBound_defined : ℒₛₑₜ-function₁[V] (indexBound ladder) := by
  let _ := order.subsetPredecessorBound_defined
  let _ := ladder.defined
  unfold indexBound
  definability

noncomputable def bound (cutoff level : V) : V := (cutoff ×ˢ cutoff) ×ˢ indexBound ladder level

theorem bound_defined : ℒₛₑₜ-function₂[V] (bound ladder) := by
  let _ := indexBound_defined ladder
  unfold bound
  definability

theorem bound_level_defined (cutoff : V) : ℒₛₑₜ-function₁[V] (bound ladder cutoff) :=
  Language.DefinableFunction₂.comp (hF := bound_defined ladder)
    (Language.DefinableFunction.const cutoff) (Language.DefinableFunction.projection 0)

theorem entry_mem (cutoff level term setTerm index : V) :
    (⟨(⟨term,setTerm⟩ₖ : V),index⟩ₖ : V) ∈ bound ladder cutoff level ↔
      term ∈ cutoff ∧ setTerm ∈ cutoff ∧ index ∈ indexBound ladder level := by
  simp only [bound,kpair_mem_iff,and_assoc]

theorem named_index_of_agreement (data : CanonicalIndexTables.Data V)
    {left right cutoff level term setTerm : V}
    (same : ∀ entry ∈ bound ladder cutoff level,
      entry ∈ CanonicalIndexTables.table order data left cutoff ↔
        entry ∈ CanonicalIndexTables.table order data right cutoff)
    (termIn : term ∈ cutoff) (setIn : setTerm ∈ cutoff)
    (inside : data.object left term ∈ data.target left setTerm)
    (admittedIndex : CanonicalEnumeration.index order (data.target left setTerm) (data.object left term) ∈
      indexBound ladder level) :
    data.object right term ∈ data.target right setTerm ∧
      CanonicalEnumeration.index order (data.target right setTerm) (data.object right term) =
        CanonicalEnumeration.index order (data.target left setTerm) (data.object left term) := by
  have original := (CanonicalIndexTables.table_entry order data left cutoff term setTerm _).mpr
    ⟨termIn,setIn,inside,rfl⟩
  have admitted := (entry_mem ladder cutoff level term setTerm _).mpr ⟨termIn,setIn,admittedIndex⟩
  have transferred := (same _ admitted).mp original
  have result := (CanonicalIndexTables.table_entry order data right cutoff term setTerm _).mp transferred
  exact ⟨result.2.2.1,result.2.2.2.symm⟩

theorem index_mem_of_injection {level target object : V}
    (injection : target ≤# ladder.level (succ level)) (inside : object ∈ target) :
    CanonicalEnumeration.index order target object ∈ indexBound ladder level :=
  CanonicalEnumeration.index_bounded_of_injection order injection inside

end OpenTuring.SetTheory.Order.CanonicalAdmission
