module
public import OpenTuring.Theory.NFU.Axioms
public import OpenTuring.Theory.NFU.Foundation.Syntax
public import Foundation.FirstOrder.LK.Eq

/-! Pure NFU as an ordinary Foundation first-order theory. The additional
equality axioms are the backend's logical equality axioms. The model theorem
identifies the remaining axioms exactly with the existing NFU SetModel
interface; no Infinity or Cantorian principle is included. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation
open FFL FFL.FirstOrder

def theory : FFL.FirstOrder.Theory language :=
  𝗘𝗤 language ∪ {sentence | ∃p, ∃member : NFU.Axiom p, sentence = ofFormula p (NFU.axiom_closed member)}

instance : 𝗘𝗤 language ⪯ theory := Entailment.WeakerThan.ofSubset fun _ member => .inl member

theorem axiom_mem {p : NFU.Formula} (member : NFU.Axiom p) :
    ofFormula p (NFU.axiom_closed member) ∈ theory := .inr ⟨p,member,rfl⟩

variable {V : Type u} [Nonempty V] [ambient : Tarski.Structure language V]
variable [Tarski.Structure.Eq language V]

theorem ofFormula_models (p : NFU.Formula) (closed : p.Closed) (env : Nat → V) :
    V↓[language] ⊧ ofFormula p closed ↔ p.eval (setPredicate ambient) (membership ambient) env := by
  have emptyEnv : (fun i : Fin 0 => env i.val) = ![] := funext fun i => Fin.elim0 i
  simpa only [models_iff,Semiformula.Realize,Semiformula.Eval,Semiformula.Evalb,emptyEnv]
    using ofFormula_eval p closed env

theorem models_theory_iff :
    V↓[language] ⊧* theory ↔ NFU.SetModel (setPredicate ambient) (membership ambient) := by
  constructor
  · intro valid
    apply NFU.SetModel.of_valid_axioms
    intro p member env
    exact (ofFormula_models p (NFU.axiom_closed member) env).mp
      (valid.models _ (axiom_mem member))
  · intro model
    refine ⟨?_⟩
    intro sentence member
    rcases member with logical | ⟨p,hp,rfl⟩
    · exact (inferInstance : V↓[language] ⊧* 𝗘𝗤 language).models _ logical
    · exact (ofFormula_models p (NFU.axiom_closed hp) (fun _ => Classical.choice ‹Nonempty V›)).mpr
        (model.valid_axioms p hp _)

omit ambient [Tarski.Structure.Eq language V] in
theorem SetModel.models_theory {S : V → Prop} {E : V → V → Prop} (model : NFU.SetModel S E) :
    letI := structureOf S E
    V↓[language] ⊧* theory := by
  let := structureOf S E
  exact models_theory_iff.mpr model

end OpenTuring.Theory.NFU.Foundation
