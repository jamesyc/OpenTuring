module
public import OpenTuring.Theory.Berkeley.ZF
@[expose] public section

namespace Berkeley_279.Theory
open OpenTuring.Logic.Membership

export OpenTuring.Theory.Berkeley
  (bijection initialOrdinal criticalPoint berkeleyAt berkeleyAxiom berkeleyAxiom_closed)

/-- The axiom predicate used by the published machine statement. -/
def Axiom : OpenTuring.Logic.Membership.Theory := OpenTuring.Theory.Berkeley.zfBerkeley

def Provable (p : Formula) : Prop := Axiom.Derives p

def Consistent : Prop := Axiom.Consistent

def Model {V : Type} (mem : V → V → Prop) : Prop := Axiom.AssignmentValid mem

theorem model_is_ZF {V : Type} {mem : V → V → Prop} (h : Model mem) :
    OpenTuring.Theory.ZF.Model mem := fun p hp => h p (Or.inl hp)
end Berkeley_279.Theory
