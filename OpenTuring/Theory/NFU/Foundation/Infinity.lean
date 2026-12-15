module
public import OpenTuring.Theory.NFU.Foundation.Extensions
public import OpenTuring.SetTheory.Membership.InfinitySentence

/-! Optional adjunction-family Infinity in the NFU proof signature. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.Foundation
open FFL FFL.FirstOrder

def withInfinity (base : FFL.FirstOrder.Theory language) : FFL.FirstOrder.Theory language :=
  adjoinMembership base OpenTuring.SetTheory.Membership.adjunctionInfinitySentence

theorem models_withInfinity_iff {V : Type u} [Nonempty V] [ambient : Tarski.Structure language V]
    [Tarski.Structure.Eq language V] (base : FFL.FirstOrder.Theory language) :
    V↓[language] ⊧* withInfinity base ↔
      V↓[language] ⊧* base ∧ OpenTuring.SetTheory.Membership.AdjunctionInfinity (membership ambient) :=
  (models_adjoinMembership_iff base _ (fun _ => Classical.choice ‹Nonempty V›)).trans
    (and_congr Iff.rfl (OpenTuring.SetTheory.Membership.eval_adjunctionInfinitySentence _))

end OpenTuring.Theory.NFU.Foundation
