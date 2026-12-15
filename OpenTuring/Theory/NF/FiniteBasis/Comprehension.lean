module
public import OpenTuring.Theory.NF.FiniteBasis.FormulaCompiler
public import OpenTuring.Theory.NF.Semantics

/-! The thirteen finite elementary requirements imply every instance of
stratified comprehension. The witness is extracted explicitly from the
compiled assignment relation by a fixed-parameter slice and singleton
preimages. -/
@[expose] public section
namespace OpenTuring.Theory.NF
open OpenTuring.Logic.Membership

namespace TypeAnnotatedFormula

def labelPrefix : Nat → (Nat → Int) → List Int
  | 0,_ => []
  | n+1,types => types 0 :: labelPrefix n (fun i => types (i+1))

theorem labelPrefix_length (n : Nat) (types : Nat → Int) : (labelPrefix n types).length = n := by
  induction n generalizing types with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ (ih _)

theorem labelPrefix_getD (n : Nat) (types : Nat → Int) (i : Nat) (within : i < n) :
    (labelPrefix n types).getD i 0 = types i := by
  induction n generalizing types i with
  | zero => exact (Nat.not_lt_zero i within).elim
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih _ i (Nat.lt_of_succ_lt_succ within)

theorem checked_of_stratified {p : Formula} {n : Nat} {types : Nat → Int}
    (scope : Bound p n) (typed : StratifiedAt types p) :
    ∃ annotated : TypeAnnotatedFormula, annotated.formula = p ∧
      annotated.check (labelPrefix n types) = true := by
  apply complete p (labelPrefix n types)
  · simpa only [labelPrefix_length] using scope
  · apply (stratifiedAt_agree scope types (TypeAnnotatedFormula.types (labelPrefix n types)) ?_).mp typed
    intro i hi
    exact (labelPrefix_getD n types i hi).symm

end TypeAnnotatedFormula

namespace FiniteBasis
variable {V : Type u} {E : V → V → Prop} (basis : FiniteBasis E)

def comprehensionSet (type : Nat) (types : List Nat) (p : TypeAnnotatedFormula) (params : Nat → V) : V :=
  basis.desingletonIterate (type+2*types.length)
    (basis.domain (basis.inter (basis.compile (type::types) p)
      (basis.rightCylinder (basis.singleton (basis.assignmentCode types params)))))

theorem comprehensionSet_spec (type : Nat) (types : List Nat) (p : TypeAnnotatedFormula)
    (valid : p.ReverseValid (type::types)) (params : Nat → V) (x : V) :
    E x (basis.comprehensionSet type types p params) ↔ eval E p.formula (pushValue params x) := by
  have represented := basis.compile_represents p (type::types) valid
  rw [comprehensionSet,basis.mem_desingletonIterate,basis.mem_domain]
  constructor
  · rintro ⟨code,member⟩
    obtain ⟨compiled,slice⟩ := (basis.mem_inter _ _ _).mp member
    have same := (basis.mem_singleton _ _).mp ((basis.pair_mem_rightCylinder _ _ _).mp slice)
    subst code
    exact (represented.at_assignment valid.bound (pushValue params x)).mp compiled
  · intro truth
    exact ⟨basis.assignmentCode types params,(basis.mem_inter _ _ _).mpr
      ⟨(represented.at_assignment valid.bound (pushValue params x)).mpr truth,
        (basis.pair_mem_rightCylinder _ _ _).mpr ((basis.mem_singleton _ _).mpr rfl)⟩⟩

include basis in
/-- The finite operation requirements derive the full NF schema. Integer
stratifications are converted to finite reverse counts with an explicit
maximum over the free-variable and binder annotations. -/
theorem comprehension (p : Formula) (stratified : Stratified p) (params : Nat → V) :
    ∃ a, ∀ x, E x a ↔ eval E p (pushValue params x) := by
  obtain ⟨n,scope⟩ := formula_bounded p
  have scope' : Bound p (n+1) := scope.mono (by omega)
  obtain ⟨types,typed⟩ := stratified
  obtain ⟨annotated,formulaEq,checked⟩ := TypeAnnotatedFormula.checked_of_stratified scope' typed
  let labels := TypeAnnotatedFormula.labelPrefix (n+1) types
  let ceiling := max annotated.maximum (TypeAnnotatedFormula.labelsMaximum labels)
  let reversed := annotated.reverse ceiling
  let counts := TypeAnnotatedFormula.reverseLabels ceiling (TypeAnnotatedFormula.labelPrefix n (fun i => types (i+1)))
  let head := (ceiling-types 0).toNat
  have valid : reversed.ReverseValid (head::counts) := annotated.reverse_valid_auto labels checked
  refine ⟨basis.comprehensionSet head counts reversed params,?_⟩
  intro x
  have result := basis.comprehensionSet_spec head counts reversed valid params x
  simpa only [reversed,TypeAnnotatedFormula.formula_reverse,formulaEq] using result

include basis in
/-- A model of the finite elementary requirements is an actual pure-NF
model. Neither comprehension nor model existence is an assumed field. -/
theorem setModel : SetModel E where
  nonempty := basis.nonempty
  extensional := basis.extensional
  comprehension := basis.comprehension

end FiniteBasis
end OpenTuring.Theory.NF
