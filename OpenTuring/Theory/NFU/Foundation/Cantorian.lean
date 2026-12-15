module
public import OpenTuring.Theory.NFU.Foundation.Extensions
public import OpenTuring.SetTheory.Cantorian.Sentence

/-! Optional full Cantorian Sets in the NFU proof signature. The sentence
and its meaning are owned by the independent Cantorian component. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation
open FFL FFL.FirstOrder

def withCS (base : FFL.FirstOrder.Theory language) : FFL.FirstOrder.Theory language :=
  adjoinMembership base OpenTuring.SetTheory.Cantorian.axiomSentence

theorem models_withCS_iff {V : Type u} [Nonempty V] [ambient : Tarski.Structure language V]
    [Tarski.Structure.Eq language V] (base : FFL.FirstOrder.Theory language) :
    V↓[language] ⊧* withCS base ↔
      V↓[language] ⊧* base ∧ OpenTuring.SetTheory.Cantorian.Axiom (membership ambient) :=
  (models_adjoinMembership_iff base _ (fun _ => Classical.choice ‹Nonempty V›)).trans
    (and_congr Iff.rfl (OpenTuring.SetTheory.Cantorian.eval_axiomSentence _))

end OpenTuring.Theory.NFU.Foundation
