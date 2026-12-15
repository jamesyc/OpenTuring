module
public import OpenTuring.Theory.NF.AxiomCertificate
public import OpenTuring.Theory.NF.FiniteAxioms.ExtensionalityDerivation
public import OpenTuring.Theory.NF.FiniteAxioms.MembershipTranslation

/-! The first five executable NF axiom certificates compile to explicit LK
derivations from the finite core. Comprehension certificates remain the
separate uniform part of the finite proof compiler. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.FixedAxiomDerivations
open FFL FFL.FirstOrder
open OpenTuring.Logic.Membership

def sourceSentence (certificate : AxiomCertificate) (checked : certificate.check = true) :
    OpenTuring.Logic.Membership.Sentence :=
  ⟨certificate.formula,axiom_closed (certificate.sound checked)⟩

def reflexivity : coreTheory.Proof (translate (sourceSentence .equalityReflexivity rfl)) :=
  CoreDerivations.reflexivity

def symmetry : coreTheory.Proof (translate (sourceSentence .equalitySymmetry rfl)) :=
  CoreDerivations.symmetry

def transitivity : coreTheory.Proof (translate (sourceSentence .equalityTransitivity rfl)) :=
  CoreDerivations.transitivity

def membership : coreTheory.Proof (translate (sourceSentence .equalityMembership rfl)) :=
  CoreDerivations.membership

def extensionality : coreTheory.Proof (translate (sourceSentence .extensionality rfl)) :=
  CoreDerivations.extensionality

def isFixed : AxiomCertificate → Bool
  | .comprehension _ _ => false
  | _ => true

theorem check_of_fixed (certificate : AxiomCertificate) (fixed : isFixed certificate = true) :
    certificate.check = true := by
  cases certificate <;> simp_all [isFixed,AxiomCertificate.check]

/-- An actual proof-value compiler for all five non-schema NF axioms. -/
def compile : (certificate : AxiomCertificate) → (fixed : isFixed certificate = true) →
    coreTheory.Proof (translate (sourceSentence certificate (check_of_fixed certificate fixed)))
  | .equalityReflexivity,_ => reflexivity
  | .equalitySymmetry,_ => symmetry
  | .equalityTransitivity,_ => transitivity
  | .equalityMembership,_ => membership
  | .extensionality,_ => extensionality
  | .comprehension _ _,fixed => Bool.noConfusion fixed

end OpenTuring.Theory.NF.FiniteAxioms.FixedAxiomDerivations
