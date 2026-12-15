module
public import OpenTuring.SetTheory.Membership.StratifiedFormulas.RelationGraph
public import OpenTuring.Theory.NF.Definability

/-! Pure NF constructs the exact Kuratowski graph of every homogeneous
stratified definable binary relation. -/
@[expose] public section

namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership

variable {V : Type u} {E R : V → V → Prop}

theorem SetModel.relationGraph_exists (model : SetModel E)
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1))) :
    ∃ graph, RelationGraph E R graph := by
  letI := model.nonempty
  exact relation.relationGraphMember.set_exists model

end OpenTuring.Theory.NF
