module
public import OpenTuring.Theory.NF.PASemantics
public import OpenTuring.Logic.StratifiedDefinitions.HomogeneousFunctions

/-! Every first-order arithmetic formula has a homogeneous stratified
membership definition on the internal natural-number domain. This supplies
all named-formula induction instances and the actual PA model, without adding
an arithmetic induction assumption to the NF model interface.
-/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.ClassicalProof OpenTuring.ClassicalProof.Arithmetic

namespace NaturalSystem
variable {V : Type u} {E : V → V → Prop}
variable (natural : NaturalSystem E) (model : SetModel E)


/-- Arithmetic terms remain homogeneous under arbitrary homogeneous finite
valuations, not only assignments of distinct variable coordinates. -/
theorem termValue_defined {n : Nat} (valuation : Nat → (Fin n → V) → V)
    (defined : ∀i, HomogeneousFunction E (valuation i)) (term : PATerm) :
    HomogeneousFunction E (fun args => natural.termValue model (fun i => valuation i args) term) := by
  induction term with
  | var i => exact defined i
  | zero => exact HomogeneousFunction.constant natural.zero
  | succ term ih => exact ih.unary natural.succ_defined
  | add a b ha hb => exact ha.binary hb (natural.add_defined model)
  | mul a b ha hb => exact ha.binary hb (natural.mul_defined model)

/-- Bind one named arithmetic variable while retaining all prior parameters. -/
def boundValuation {n : Nat} (valuation : Nat → (Fin n → V) → V) (x : Nat) :
    Nat → (Fin (n+1) → V) → V :=
  fun i args => Function.update (fun j => valuation j (fun k => args k.succ)) x (args 0) i

theorem boundValuation_defined [Nonempty V] {n : Nat} (valuation : Nat → (Fin n → V) → V)
    (defined : ∀i, HomogeneousFunction E (valuation i)) (x i : Nat) :
    HomogeneousFunction E (boundValuation valuation x i) := by
  by_cases same : i = x
  · subst i
    have values : boundValuation valuation x x = (fun args => args 0) := by
      funext args
      simp [boundValuation]
    rw [values]
    exact HomogeneousFunction.projection 0
  · have values : boundValuation valuation x i = (fun args => valuation i (fun j => args j.succ)) := by
      funext args
      simp [boundValuation,same]
    rw [values]
    exact (defined i).rename Fin.succ

/-- Guarded arithmetic semantics is defined by a stratified membership formula
with all displayed arguments at the same relative type. -/
theorem guarded_defined (p : PAFormula) {n : Nat} (valuation : Nat → (Fin n → V) → V)
    (defined : ∀i, HomogeneousFunction E (valuation i)) :
    Definable E (fun _ : Fin n => 0)
      (fun args => natural.Guarded model p (fun i => valuation i args)) := by
  let := model.nonempty
  induction p generalizing n with
  | bot => exact Definable.falsity
  | eq a b =>
    exact (natural.termValue_defined model valuation defined a).equal
      (natural.termValue_defined model valuation defined b)
  | and p q hp hq => exact (hp valuation defined).and (hq valuation defined)
  | or p q hp hq => exact (hp valuation defined).or (hq valuation defined)
  | imp p q hp hq => exact (hp valuation defined).imp (hq valuation defined)
  | all x p ih =>
    have body := ih (boundValuation valuation x)
      (boundValuation_defined valuation defined x)
    have domain : Definable E (fun _ : Fin (n+1) => 0)
        (fun args => E (args 0) natural.domain) := Definable.mem_parameter 0 natural.domain
    exact (domain.imp body).all_first.congr (fun _ => Iff.rfl)
  | ex x p ih =>
    have body := ih (boundValuation valuation x)
      (boundValuation_defined valuation defined x)
    have domain : Definable E (fun _ : Fin (n+1) => 0)
        (fun args => E (args 0) natural.domain) := Definable.mem_parameter 0 natural.domain
    exact (domain.and body).ex_first.congr (fun _ => Iff.rfl)

/-- The formula used in one induction instance has a genuine homogeneous
membership definition, with all other arithmetic variables supplied as parameters. -/
theorem induction_predicate_defined (x : Nat) (p : PAFormula) (env : Nat → natural.Carrier) :
    Definable E (fun _ : Fin 1 => 0)
      (fun args => natural.Guarded model p
        (Function.update (fun i => (env i).val) x (args 0))) := by
  let := model.nonempty
  let valuation : Nat → (Fin 1 → V) → V :=
    fun i args => Function.update (fun j => (env j).val) x (args 0) i
  have defined (i : Nat) : HomogeneousFunction E (valuation i) := by
    by_cases same : i = x
    · subst i
      simpa only [valuation,Function.update_self] using
        (HomogeneousFunction.projection (E := E) (0 : Fin 1))
    · simpa only [valuation,Function.update_of_ne same] using
        (HomogeneousFunction.constant (E := E) (n := 1) (env i).val)
  exact natural.guarded_defined model p valuation defined

/-- Full first-order induction follows from NF's proved stratified induction
on the homogeneous finite-cardinal natural domain. -/
theorem paFormulaInduction :
    @FormulaInduction natural.Carrier (natural.paStructure model) (fun _ => True) := by
  let := natural.paStructure model
  refine ⟨?_⟩
  intro x p _ env base step
  let P : V → Prop := fun a => natural.Guarded model p
    (Function.update (fun i => (env i).val) x a)
  have reading (a : V) (member : E a natural.domain) :
      P a ↔ @PAFormula.HoldsIn natural.Carrier (natural.paStructure model)
        (Function.update env x ⟨a,member⟩) p := by
    have result := natural.guarded_subtype model p (Function.update env x ⟨a,member⟩)
    rw [natural.subtype_update_values] at result
    exact result
  have all := natural.induction P (natural.induction_predicate_defined model x p env)
    ((reading natural.zero natural.zero_mem).mpr base)
    (fun a member property => (reading (natural.succ a) (natural.succ_mem a member)).mpr
      (step ⟨a,member⟩ ((reading a member).mp property)))
  intro a
  exact (reading a.val a.property).mp (all a.val a.property)

/-- A pure NF model supplies a model of every named first-order PA axiom. -/
theorem paModel : @PAModel natural.Carrier (natural.paStructure model) := by
  let := natural.paStructure model
  exact {
    toOperationLaws := natural.paArithmeticLaws model
    toFormulaInduction := natural.paFormulaInduction model }

end NaturalSystem
end OpenTuring.Theory.NF
