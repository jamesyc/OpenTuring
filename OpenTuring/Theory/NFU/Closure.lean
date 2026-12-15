module
public import OpenTuring.Theory.NFU.Definability
public import OpenTuring.SetTheory.Membership.StratifiedFormulas.Closure

/-! Least internal closures in NFU, using the same stratified intersection
formula as pure NF. No extensionality for urelements is needed. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Membership
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E R : V → V → Prop} [Nonempty V]

theorem generated_exists (model : SetModel S E)
    (relation : Definable E (fun _ : Fin 2 => 0) (fun args => R (args 0) (args 1)))
    (seed : V) : ∃closure, S closure ∧ Generated E R seed closure :=
  model.set_exists (P := fun x => ∀a, Subset E seed a → RelationClosed E R a → E x a)
    (relation.generatedMembers seed)

end OpenTuring.Theory.NFU.SetModel
