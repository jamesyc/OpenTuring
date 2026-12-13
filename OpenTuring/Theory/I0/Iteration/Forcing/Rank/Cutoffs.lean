module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.InitialWidth
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.IterationModel

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.OrdinalChoice
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevelDef cumulativeLevel_defines)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Choiceless strong inaccessibility, using ordinal bounds on the range
of each function from an earlier cumulative level. -/
@[expose] def Inaccessible (ν : V) : Prop :=
  IsOrdinal ν ∧ (ω : V) ∈ ν ∧ ∀ β ∈ ν, ∀ f ∈ ν ^ cumulativeLevel β, ∃ b ∈ ν, range f ⊆ b

def inaccessibleDef : SetTheorySemisentence 1 :=
  “ν. !IsOrdinal.dfn ν ∧ (∃ w ∈ ν, !isω w) ∧ ∀ β ∈ ν, ∃ D, !cumulativeLevelDef D β ∧
    ∀ f, !OpenTuring.SetTheory.Graphs.functionGraph f ν D → ∃ b ∈ ν, ∃ r, !range.dfn r f ∧ !isSubsetOf r b”

theorem inaccessible_defines : ℒₛₑₜ-predicate[V] Inaccessible via inaccessibleDef := .mk fun v => by
  simp [inaccessibleDef,Inaccessible,IsOrdinal.defined.iff,ω.defined.iff,cumulativeLevel_defines.iff,
    OpenTuring.SetTheory.Graphs.functionGraph_defines.iff,range.defined.iff,Subset.defined_isSubsetOf.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

private def shortDef : SetTheorySemisentence 1 := “γ. ∀ β ∈ γ, !OrdinalChoice.formula β”
def shortChoiceExpr := OpenTuring.FirstOrder.MembershipFragment.lower shortDef id Empty.elim

theorem shortChoice_eval (γ : V) : shortChoiceExpr.eval (· ∈ ·) ![γ] ↔ ∀ β ∈ γ, HistoryChoice β := by
  have read := OpenTuring.FirstOrder.MembershipFragment.lower_eval (V := V) shortDef id Empty.elim ![γ]
  have hc : ℒₛₑₜ-predicate[V] HistoryChoice via OrdinalChoice.formula := by
    refine .mk fun v => ?_
    have eq : v = ![v 0] := by funext i; exact Fin.cases rfl (fun j => j.elim0) i
    exact (Iff.of_eq (congrArg (fun w => OrdinalChoice.formula.Evalb w) eq)).trans (formula_eval (v 0))
  simpa [shortChoiceExpr,shortDef,Semiformula.Evalb.eq_1,Function.comp_id,Empty.eq_elim,hc.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const] using read

def ForcesShort (Q o one γ : V) : Prop :=
  ∀ p ∈ Q, ForcesBelow Q o p shortChoiceExpr ![checkName one γ]

def forcesShortDef : SetTheorySemisentence 4 :=
  let force := forcesBelowDef shortChoiceExpr
  “Q o one γ. ∃ t, !checksDef one γ t ∧ ∀ p ∈ Q, !force Q o p t”

theorem forcesShort_defines : ℒₛₑₜ-relation₄[V] ForcesShort via forcesShortDef := by
  have force : Defined (fun v : Fin 4 → V => ForcesBelow (v 0) (v 1) (v 2) shortChoiceExpr ![v 3]) (forcesBelowDef shortChoiceExpr) := by
    refine .mk fun v => ?_
    have eq : (fun i : Fin 1 => v i.succ.succ.succ) = ![v 3] := by funext i; exact Fin.cases rfl (fun j => j.elim0) i
    exact eq ▸ (forcesBelow_defines (V := V) shortChoiceExpr).iff v
  exact .mk fun v => by simp [forcesShortDef,ForcesShort,checks_defines.iff,← checkName_iff,force.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

theorem forcesShort_iff [Countable V] {Q o one : V}
    (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines o a b → Refines o b c → Refines o a c)
    (refl : ∀ p ∈ Q, Refines o p p) (inQ : one ∈ Q) (top : ∀ p ∈ Q, Refines o p one) (γ : V) :
    ForcesShort Q o one γ ↔ ∀ H : GroundGeneric Q (Refines o),
      letI := generic_extension_zf trans H refl inQ top
      ∀ β ∈ check trans H refl one γ, HistoryChoice β := by
  have law (H : GroundGeneric Q (Refines o)) :
      letI := generic_extension_zf trans H refl inQ top
      shortChoiceExpr.eval (quotientMembership trans H refl) (Quotient.mk (nameSetoid trans H refl) ∘ ![checkName one γ]) ↔
        ∀ β ∈ check trans H refl one γ, HistoryChoice β := by
    letI := generic_extension_zf trans H refl inQ top
    have vector : Quotient.mk (nameSetoid trans H refl) ∘ ![checkName one γ] = ![check trans H refl one γ] := by
      funext i
      exact Fin.cases rfl (fun j => j.elim0) i
    exact vector.symm ▸ shortChoice_eval (check trans H refl one γ)
  constructor
  · intro all H
    obtain ⟨p,hp⟩ := H.inhabited
    exact (law H).mp ((below_iff_every_generic trans refl (H.condition _ hp) _ _).mp (all p (H.condition _ hp)) H hp)
  · intro all p hp
    exact (below_iff_every_generic trans refl hp _ _).mpr fun H _ => (law H).mpr (all H)

/-- A candidate successor cutoff in Woodin's iteration. The previous
stage and the collapse after it are tested with the same internal
forcing predicates as the generic model construction. -/
@[expose] def Admissible (Q o one γ ν : V) : Prop :=
  let A := rankLevyName Q o one γ ν
  Inaccessible ν ∧ γ ∈ ν ∧
    (ForcesShort Q o one γ → ForcesShort (successorPoset Q o A) (successorOrder Q o A) (⟨one,∅⟩ₖ : V) ν)

def admissibleDef : SetTheorySemisentence 5 :=
  “Q o one γ ν. !inaccessibleDef ν ∧ γ ∈ ν ∧ ∃ A P R z t, !rankLevyNameDef A Q o one γ ν ∧
    !successorPosetDef P Q o A ∧ !successorOrderDef R Q o A ∧ !isEmpty z ∧ !kpair.dfn t one z ∧
    (!forcesShortDef Q o one γ → !forcesShortDef P R t ν)”

theorem admissible_defines : Defined (fun v : Fin 5 → V => Admissible (v 0) (v 1) (v 2) (v 3) (v 4)) admissibleDef := by
  have empty : Defined (fun a : Fin 1 → V => a 0 = ∅) isEmpty :=
    .mk fun a => by simpa [isEmpty,SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := a 0))
  exact .mk fun v => by simp [admissibleDef,Admissible,inaccessible_defines.iff,rankLevyName_defines.iff,successorPoset_defines.iff,
    successorOrder_defines.iff,empty.iff,kpair.defined.iff,forcesShort_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

theorem least_admissible {Q o one γ ν : V} (witness : Admissible Q o one γ ν) :
    ∃ δ : Ordinal V, Admissible Q o one γ δ.val ∧
      ∀ ξ : Ordinal V, Admissible Q o one γ ξ.val → δ ≤ ξ := by
  have d : ℒₛₑₜ-predicate[V] (Admissible Q o one γ) := Definable.substitution admissible_defines.to_definable
    (f := ![fun _ => Q,fun _ => o,fun _ => one,fun _ => γ,fun v : Fin 1 → V => v 0]) (by
      intro i
      fin_cases i <;> first | exact DefinableFunction.const _ | exact DefinableFunction.projection 0)
  exact exists_minimal _ d ⟨witness.1.1.toOrdinal,witness⟩

end OpenTuring.SetTheory.Forcing.Iteration
