module
public import OpenTuring.Theory.NF.Graphs
public import OpenTuring.SetTheory.Cantorian.Basic

/-! Cantorian constructions available already in pure NF.
The generic Cantorian predicates and graph proofs are reused; only their
stratified set-existence requirements are discharged in this module. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.Logic.Membership
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Cantorian

variable {V : Type u} {E : V → V → Prop}

namespace SetModel
variable (model : SetModel E)
include model

/-- Singleton images are supplied by pure stratified comprehension. -/
theorem singletonImage_exists (a : V) : ∃ image, SingletonImage E a image := by
  let body : Formula := (ScopedFormula.ex (ScopedFormula.both
    (ScopedFormula.memAt (0 : Fin 3) 2) (ScopedFormula.pair 0 0 1))).formula
  have typed : Stratified body := by
    refine ⟨fun _ => 1, 0, rfl, ?_⟩
    apply stratifiedAt_pair <;> rfl
  obtain ⟨image, spec⟩ := model.comprehension body typed (fun _ => a)
  refine ⟨image, fun y => (spec y).trans ?_⟩
  simp [body, pushValue]

theorem stronglyCantorian_implies_cantorian {a : V} (h : IsStronglyCantorian E a) :
    IsCantorian E a :=
  h.isCantorian model.extensional model.pair_exists (model.singletonImage_exists a)

/-- A bijection from the singleton image back to the set proves Cantorianity. -/
theorem cantorian_of_reverseBijection {a image graph : V}
    (imageSpec : SingletonImage E a image) (bijection : Bijection E image a graph) :
    IsCantorian E a := by
  obtain ⟨inverse, reversal⟩ := model.inverseGraph_exists graph
  exact isCantorian_of_reverseBijection model.pair_exists imageSpec bijection reversal

end SetModel
end OpenTuring.Theory.NF
