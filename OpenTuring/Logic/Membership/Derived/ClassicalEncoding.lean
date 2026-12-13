module
public import OpenTuring.Logic.Membership.Derived.Quantifiers
@[expose] public section
namespace OpenTuring.Logic.Membership

theorem nd_double_negation (Γ : Context) (p : Formula) :
 ND (.seq Γ (.imp (.imp (.imp p .bot) .bot) p)) := by
 apply ND.ii
 apply ND.ie (ND.pc _ p .bot)
 apply ND.ii
 apply ND.exp
 exact ND.ie (a := .imp p .bot) (ND.ctx (by simp)) (ND.ctx (by simp))

end OpenTuring.Logic.Membership
