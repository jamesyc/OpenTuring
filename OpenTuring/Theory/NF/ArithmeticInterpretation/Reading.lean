module
public import OpenTuring.Theory.NF.ArithmeticInterpretation.Templates
public import OpenTuring.Arithmetic.Model.PA.Foundation
public import OpenTuring.Arithmetic.Interpretation.TotalizedDirect
public import Mathlib.Tactic.FinCases

/-! The fixed pure-NF templates read the PA model already constructed from
finite cardinals. The generic total-domain interpretation is then available
without changing NF's natural-number domain or its operations. -/
@[expose] public section
namespace OpenTuring.Theory.NF.ArithmeticInterpretation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open OpenTuring.Arithmetic.Model OpenTuring.ClassicalProof.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic.Translation

variable {V : Type u} [SetStructure V] [Nonempty V]
    (model : SetModel (fun x y : V => x ∈ y))

abbrev Numbers := OrderedCarrier (PAM model.canonicalNaturals.Carrier)

@[instance_reducible] noncomputable def numberStructure : ORingStructure (Numbers model) :=
  letI := model.canonicalNaturals.paStructure model
  inferInstance

omit [Nonempty V] in
theorem numbers_paModel : letI := numberStructure model
    (Numbers model)↓[ℒₒᵣ] ⊧* 𝗣𝗔 := by
  let := model.canonicalNaturals.paStructure model
  let : Fact (PAM model.canonicalNaturals.Carrier ⊨ OpenTuring.Arithmetic.Model.PA) :=
    ⟨model.canonicalNaturals_paModel⟩
  exact OrderedCarrier.foundation_paModel

def numberEmbedding : Numbers model ↪ V where
  toFun x := x.raw.raw.val
  inj' _ _ h := OrderedCarrier.eq_of_raw_eq (PAM.ext (Subtype.ext h))

omit [Nonempty V] in
theorem numberEmbedding_eq (x y : Numbers model) :
    numberEmbedding model x = numberEmbedding model y ↔ x = y :=
  (numberEmbedding model).injective.eq_iff

noncomputable def reading : letI := numberStructure model
    templates.ModelReading V (Numbers model) := by
  letI := model.canonicalNaturals.paStructure model
  letI : Fact (PAM model.canonicalNaturals.Carrier ⊨ OpenTuring.Arithmetic.Model.PA) :=
    ⟨model.canonicalNaturals_paModel⟩
  refine {
    embed := numberEmbedding model
    domain := ?_
    relation := ?_
    function := ?_ }
  · intro x
    change V ⊧/![x] domainFormula ↔ ∃ a, numberEmbedding model a = x
    rw [domain_eval model]
    refine ⟨fun h => ⟨⟨⟨⟨x,h⟩⟩⟩,rfl⟩,?_⟩
    rintro ⟨a,h⟩
    rw [←h]
    exact a.raw.raw.property
  · intro k r v
    cases r with
    | eq =>
      change numberEmbedding model (v 0) = numberEmbedding model (v 1) ↔ v 0 = v 1
      exact numberEmbedding_eq model (v 0) (v 1)
    | lt =>
      change V ⊧/(numberEmbedding model ∘ v) ltFormula ↔ v 0 < v 1
      have values : numberEmbedding model ∘ v =
          ![numberEmbedding model (v 0),numberEmbedding model (v 1)] := by
        ext i
        fin_cases i <;> rfl
      rw [values,lt_eval model]
      change (∃ d, d ∈ model.canonicalNaturals.domain ∧
        model.canonicalNaturals.add model (v 0).raw.raw.val
          (model.canonicalNaturals.succ d) = (v 1).raw.raw.val) ↔
        ∃ d : PAM model.canonicalNaturals.Carrier,
          addA _ (v 0).raw (succA _ d) = (v 1).raw
      constructor
      · rintro ⟨d,hd,sum⟩
        exact ⟨⟨⟨d,hd⟩⟩,PAM.ext (Subtype.ext sum)⟩
      · rintro ⟨d,sum⟩
        exact ⟨d.raw.val,d.raw.property,congrArg (fun z => z.raw.val) sum⟩
  · intro k f v out
    cases f with
    | zero =>
      change V ⊧/(numberEmbedding model out :> numberEmbedding model ∘ v) zeroFormula ↔ out = 0
      have values : numberEmbedding model out :> numberEmbedding model ∘ v =
          ![numberEmbedding model out] := by ext i; fin_cases i; rfl
      rw [values,zero_eval model]
      exact (numberEmbedding_eq model out 0)
    | one =>
      change V ⊧/(numberEmbedding model out :> numberEmbedding model ∘ v) oneFormula ↔ out = 1
      have values : numberEmbedding model out :> numberEmbedding model ∘ v =
          ![numberEmbedding model out] := by ext i; fin_cases i; rfl
      rw [values,one_eval model,eq_comm]
      exact numberEmbedding_eq model out 1
    | add =>
      change V ⊧/(numberEmbedding model out :> numberEmbedding model ∘ v) addFormula ↔ out = v 0 + v 1
      have values : numberEmbedding model out :> numberEmbedding model ∘ v =
          ![numberEmbedding model out,numberEmbedding model (v 0),numberEmbedding model (v 1)] := by
        ext i
        fin_cases i <;> rfl
      rw [values,add_eval model,eq_comm]
      exact numberEmbedding_eq model out (v 0 + v 1)
    | mul =>
      change V ⊧/(numberEmbedding model out :> numberEmbedding model ∘ v) mulFormula ↔ out = v 0 * v 1
      have values : numberEmbedding model out :> numberEmbedding model ∘ v =
          ![numberEmbedding model out,numberEmbedding model (v 0),numberEmbedding model (v 1)] := by
        ext i
        fin_cases i <;> rfl
      rw [values,mul_eval model,eq_comm]
      exact numberEmbedding_eq model out (v 0 * v 1)

def interpretation : OpenTuring.Arithmetic.Interpretation.Interp ℒₛₑₜ :=
  OpenTuring.Arithmetic.Interpretation.totalized templates

noncomputable def projection : V → Numbers model :=
  letI := numberStructure model
  OpenTuring.Arithmetic.Interpretation.totalProject (reading model)

theorem total_reading (e : V) : letI := numberStructure model
    OpenTuring.Arithmetic.Interpretation.Reads interpretation e (projection model) := by
  let := numberStructure model
  exact OpenTuring.Arithmetic.Interpretation.reads_totalized (reading model) e

end OpenTuring.Theory.NF.ArithmeticInterpretation
