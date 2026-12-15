module
public import OpenTuring.Theory.NFU.RecurrentPatterns
public import OpenTuring.SetTheory.Classes.RecurrenceCapabilities

/-! The class capabilities are consequences of NFU and full CS. Infinity
is not needed for these two capabilities; clients requiring a ZF host add
the already proved fixed-Infinity construction separately. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Cantorian
open OpenTuring.SquareRepresentation
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E) (cs : Axiom E)

theorem fixed_classComprehension : (model.fixedSquareContext cs).ClassComprehension := by
  intro r formula
  exact ⟨⟨r,model.fixed_binaryFormula_defined cs formula⟩,fun _ _ => Iff.rfl⟩

theorem fixed_coherentRecurrence : (model.fixedSquareContext cs).CoherentRecurrence := by
  intro b
  obtain ⟨trace,_,recurrent⟩ := model.coherent_recurrent_pattern cs b
  let result : model.FixedRelation := ⟨fun x _ => E x.val trace,
    ⟨fun x _ => E x trace,Definable.mem_parameter 0 trace,fun _ _ => Iff.rfl⟩⟩
  exact ⟨result,recurrent⟩

end OpenTuring.Theory.NFU.SetModel
