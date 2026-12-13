module
public import OpenTuring.Theory.ZF.Source.Schemas.Definitions
public import OpenTuring.Theory.ZF.SchemaScope

open OpenTuring.SetTheory.Axioms

open OpenTuring.Logic.Membership
@[expose] public section
namespace OpenTuring.SetTheory.Representation
open OpenTuring.Logic.Membership
open OpenTuring.Theory.ZF

theorem separationSchema_in_zfr (n : Nat) (p : Formula) (hp : Bound p (n + 1)) :
    OpenTuring.Theory.ZF.Axiom (separationSchema n p) :=
  Or.inr (Or.inl ⟨n, p, hp, rfl⟩)

theorem replacementSchema_in_zfr (n : Nat) (p : Formula) (hp : Bound p (n + 2)) :
    OpenTuring.Theory.ZF.Axiom (replacementSchema n p) :=
  Or.inr (Or.inr ⟨n, p, hp, rfl⟩)

end OpenTuring.SetTheory.Representation
