module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MixedWindow
public import OpenTuring.SetTheory.Order.FiniteCanonicalDomains
public import OpenTuring.SetTheory.Coding.SetSequencePrepend

/-! Canonical domains of actual adjacent evaluated sets agree whenever
the three concrete flags hold. Internal finite induction propagates the
same admission bound through an arbitrary finite interval of positions. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Supported.Tower OpenTuring.SetTheory.Recursion
open OpenTuring.SetTheory.Coding.FormulaWords
open OpenTuring.OmegaInterpretation (arithmeticTranslation projectOmega model_mem_omega lt_iff_mem val_add val_add_one val_zero)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation

noncomputable def membersAtPosition (placement code position : V) : V :=
  objectExtension (pool ladder top) (books ladder top) (decoders ladder top)
    (SupportedAlgebra.eval ladder top placement code (succ position)) (znth placement position)

theorem membersAtPosition_defined : ℒₛₑₜ-function₃[V] (membersAtPosition ladder top) := by
  unfold membersAtPosition
  apply Language.DefinableFunction₅.comp (hF := objectExtension_defines.to_definable)
  · exact Language.DefinableFunction.const (pool ladder top)
  · exact Language.DefinableFunction.const (books ladder top)
  · exact Language.DefinableFunction.const (decoders ladder top)
  · exact Language.DefinableFunction₃.comp (hF := SupportedAlgebra.eval_defined ladder top)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1)
      (Language.DefinableFunction₁.comp (F := succ) (Language.DefinableFunction.projection 2))
  · definability

theorem membersAtPosition_read (placement : V) (code base : N) (offset : Nat) :
    membersAtPosition ladder top placement code.val (base+(offset : N)).val =
      membersAt ladder top placement base code offset := by
  simp only [membersAtPosition,membersAt,evalAt,level,position,Nat.cast_add,Nat.cast_one,
    ←add_assoc,val_add_one]

noncomputable def memberInterval (placement code start index : V) : V :=
  membersAtPosition ladder top placement code (OpenTuring.OmegaInterpretation.add start index)

theorem memberInterval_defined (placement code start : V) :
    ℒₛₑₜ-function₁[V] (memberInterval ladder top placement code start) := by
  unfold memberInterval
  exact Language.DefinableFunction₃.comp (hF := membersAtPosition_defined ladder top)
    (Language.DefinableFunction.const placement) (Language.DefinableFunction.const code) (by definability)

theorem memberInterval_read (placement : V) (code start index : N) :
    memberInterval ladder top placement code.val start.val index.val =
      membersAt ladder top placement (start+index) code 0 := by
  rw [memberInterval,←val_add]
  simpa only [Nat.cast_zero,add_zero] using membersAtPosition_read ladder top placement code (start+index) 0

theorem evaluated_domain_constant {placement : V} (graph object start last : N)
    (windows : ∀ index : N, index < last → Window top placement (start+index))
    (flags : ∀ index : N, index < last → ∀ tag,
      CantorianSelectors.Context.condition ladder top tag (flagContext ladder top placement (start+index) graph object)) :
    CanonicalEnumeration.domain order (membersAt ladder top placement start object 0) =
      CanonicalEnumeration.domain order (membersAt ladder top placement (start+last) object 0) := by
  have successive : ∀ index ∈ last.val,
      CanonicalEnumeration.domain order (memberInterval ladder top placement object.val start.val index) =
        CanonicalEnumeration.domain order (memberInterval ladder top placement object.val start.val (succ index)) := by
    intro index inside
    have natural := IsTransitive.ω.mem_trans inside (model_mem_omega last)
    have projected := Omega.project_value_of_mem natural
    have smaller : projectOmega index < last := (lt_iff_mem _ _).mpr (projected.symm ▸ inside)
    have first := memberInterval_read ladder top placement object start (projectOmega index)
    have second := memberInterval_read ladder top placement object start (projectOmega index+1)
    rw [projected] at first
    rw [val_add_one,projected] at second
    rw [first,second]
    have actual := (windows (projectOmega index) smaller).flag_domain_eq graph object (flags _ smaller)
    have same : membersAt ladder top placement (start+(projectOmega index+1)) object 0 =
        membersAt ladder top placement (start+projectOmega index) object 1 := by
      rw [←membersAtPosition_read ladder top placement object (start+(projectOmega index+1)) 0,
        ←membersAtPosition_read ladder top placement object (start+projectOmega index) 1]
      simp only [Nat.cast_zero,Nat.cast_one,add_zero,add_assoc]
    rw [same]
    exact actual.symm
  have result := CanonicalEnumeration.finite_domain_constant order
    (memberInterval ladder top placement object.val start.val)
    (memberInterval_defined ladder top placement object.val start.val) (model_mem_omega last) successive
    ((cases_mem_succ_nat (model_mem_omega last)).1) (mem_succ_self last.val)
  have first := memberInterval_read ladder top placement object start (0 : N)
  simp only [val_zero,add_zero] at first
  rw [first,memberInterval_read] at result
  exact result

theorem evaluated_domain_bounded {placement upper : V} (graph object start last : N)
    (windows : ∀ index : N, index < last → Window top placement (start+index))
    (flags : ∀ index : N, index < last → ∀ tag,
      CantorianSelectors.Context.condition ladder top tag (flagContext ladder top placement (start+index) graph object))
    (injection : membersAt ladder top placement start object 0 ≤# upper) :
    CanonicalEnumeration.domain order (membersAt ladder top placement (start+last) object 0) ⊆
      order.subsetPredecessorBound upper := by
  rw [←evaluated_domain_constant ladder top graph object start last windows flags]
  exact CanonicalEnumeration.domain_bounded_of_injection order injection

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
