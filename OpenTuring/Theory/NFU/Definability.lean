module
public import OpenTuring.Theory.NFU.Semantics
public import OpenTuring.Logic.StratifiedDefinitions

/-! Reuse of the existing stratified membership-formula compiler in NFU.
The result includes sethood of the comprehension witness. No extensionality
for arbitrary urelements is introduced by this adapter.
-/
@[expose] public section

namespace OpenTuring.Theory.NFU
open OpenTuring.Logic.Membership
open NF (Definable withParameters)

namespace SetModel
variable {V : Type u} {S : V → Prop} {E : V → V → Prop}

theorem set_exists (model : SetModel S E) {P : V → Prop} {t : Int}
    (defined : Definable E (fun _ : Fin 1 => t) (fun args => P (args 0))) :
    ∃a, S a ∧ ∀x, E x a ↔ P x := by
  obtain ⟨p,parameters,levels,typed,correct⟩ := defined
  obtain ⟨a,setA,spec⟩ := model.membership_comprehension p ⟨_,typed⟩ parameters
  refine ⟨a,setA,fun x => (spec x).trans ?_⟩
  have same : withParameters (fun _ : Fin 1 => x) parameters = pushValue parameters x := by
    funext i
    cases i <;> simp [withParameters,pushValue]
  simpa only [same] using correct (fun _ => x)

end SetModel
end OpenTuring.Theory.NFU
