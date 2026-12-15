module
public import OpenTuring.Theory.NF.Definability
public import OpenTuring.SetTheory.Membership.StratifiedFormulas.RelationImage

/-! Stratified images under any homogeneous definable binary relation. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Membership

variable {V : Type u} {E R : V → V → Prop}

namespace SetModel
variable (model : SetModel E)
include model

theorem relationImage_exists
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
    (source : V) : ∃ image, RelationImage E R source image := by
  have member : Definable E (fun _ : Fin 2 => 0) (fun args => E (args 0) source) :=
    Definable.mem_parameter 0 source
  have predicate : Definable E (fun _ : Fin 1 => 0)
      (fun args => ∃ x, E x source ∧ R x (args 0)) := (member.and relation).ex_first
  exact predicate.set_exists model

end SetModel
end OpenTuring.Theory.NF
