module
public import OpenTuring.Theory.ZF.Adapters.Membership
public import OpenTuring.SetTheory.Membership.RankExistence

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Logic.FirstOrder.ZFModel

theorem rank_exists {V : Type} {E : V → V → Prop} (model : ZFModel E)
    {height : V} (ord : Internal.OrdinalLike E height) : ∃ stage, Internal.RankLike E height stage :=
  OpenTuring.SetTheory.Membership.rank_exists (model.operations (fun _ => height)) model.pureSchemas ord
    (fun _ _ bad _ => model.foundation (fun _ => height) bad)

theorem rank_unique {V : Type} {E : V → V → Prop} (model : ZFModel E)
    {height a b : V} (left : Internal.RankLike E height a) (right : Internal.RankLike E height b) :
    a = b :=
  OpenTuring.SetTheory.Membership.rank_unique (model.extensional (fun _ => height))
    model.pureSchemas.separation (model.foundation (fun _ => height)) left right

end OpenTuring.Logic.FirstOrder.ZFModel
