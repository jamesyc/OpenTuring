module
public import OpenTuring.Rewriting.Encoded.GuardedPattern
@[expose] public section

open OpenTuring.Rewriting
open OpenTuring.Encoding.Words

namespace OpenTuring.Calculus.RelationEquations.Guarded.Templates


/-- The equation table uses exactly four capture slots. -/
abbrev Pattern := GuardedPattern (Fin 4)

abbrev Instruction := PatternInstruction (Fin 4)

/-- Slot d ranges over closed terms whose tags are all at least three,
including uninterpreted symbols. -/
def Guarded (t : RawTerm) : Prop := ∀ token ∈ t.tokens, 3 ≤ token.tag

/-- The other three capture slots are unrestricted. -/
def admissible (values : Fin 4 → RawTerm) : Prop := Guarded (values 3)

abbrev Equation := GuardedPattern.Equation (Fin 4)

def a : Pattern := .capture 0
def b : Pattern := .capture 1
def c : Pattern := .capture 2
def d : Pattern := .capture 3
def J : Pattern := .constant 0
def D : Pattern := .constant 1
def E : Pattern := .constant 2
def K : Pattern := .constant 3
def I : Pattern := .constant 5
def choice : Pattern → Pattern := .unary 1
def neg : Pattern → Pattern := .unary 3
def converse : Pattern → Pattern := .unary 4
def nand : Pattern → Pattern → Pattern := .binary 3
def product : Pattern → Pattern → Pattern := .binary 4

def inclusion : Pattern := neg (product (converse E) (neg E))
def stages : Pattern := product (converse (choice inclusion)) (choice inclusion)
def top : Pattern := nand (neg E) E

def converse_nand : Equation :=
  ((nand (converse a) (converse b)),
   (converse (nand a b)))

def right_identity : Equation :=
  ((product a I),
   a)

/-- Boolean meet written using the exact NAND and complement tags. -/
def meet (x y : Pattern) : Pattern := neg (nand x y)

def factorImage : Pattern :=
  (product
    (neg
      (nand
        (neg (product (neg (product (converse E) (neg (nand (choice a) a)))) E))
        (neg (product (converse E) (product (neg (nand (choice a) a)) (neg E))))))
    top)

def factorAdjunction : Pattern :=
  (nand (product (converse a) (neg (nand (neg (product a b)) c))) b)

def factorPreservation : Pattern :=
  (nand (product d J) (product J (neg d)))

def factorCoverage : Pattern :=
  (nand a (neg (product (neg (nand (choice a) a)) top)))

def factorFunction : Pattern :=
  (nand (product (converse (choice a)) (choice a)) (neg I))

def factorExtensionality : Pattern :=
  (nand (converse inclusion) (neg (nand inclusion (neg I))))

def guarded_bundle : Equation :=
  (meet factorImage (meet factorAdjunction
    (meet factorPreservation (meet factorCoverage (meet factorFunction factorExtensionality)))), top)

def stage_equation : Equation :=
  ((product inclusion (product stages (product E stages))),
   (product E stages))

def boolean_left : Equation :=
  (a,
   (neg (nand (neg (neg (nand (neg a) b))) a)))

def product_assoc : Equation :=
  ((product a (product b c)),
   (product (product a b) c))

def domain : Equation :=
  ((neg (nand I (product J top))),
   D)

def boolean_right : Equation :=
  ((neg (nand b (neg (nand c a)))),
   (neg (nand (neg (neg (nand (neg a) b))) (neg (nand c b)))))

def domain_closure : Equation :=
  ((neg (nand I (product K (product stages top)))),
   D)

def membership_seed : Equation :=
  (K,
   (product E D))

/-- The emitted template order, with the compiler's orientation and slot numbering. -/
def equations : List Equation :=
  [converse_nand, right_identity, guarded_bundle, stage_equation, boolean_left,
   product_assoc, domain, boolean_right, domain_closure, membership_seed]

def equationInstructions (eq : Equation) : List Instruction :=
  eq.1.instructions ++ .reverse :: eq.2.instructions

def isGuardedCapture : Instruction → Bool
  | .capture slot => slot.val == 3
  | _ => false

theorem template_shape :
    equations.length = 10 ∧
    (equations.map fun eq => eq.1.instructions.length + eq.2.instructions.length).sum = 258 ∧
    ((equations.flatMap equationInstructions).filter isGuardedCapture).length = 2 := by
  decide +kernel

end OpenTuring.Calculus.RelationEquations.Guarded.Templates

namespace OpenTuring.Calculus.RelationEquations.Guarded

/-- Ground derivability for a supplied table with the fourth-slot guard. -/
abbrev DerivesFrom := OpenTuring.Rewriting.GuardedPattern.DerivesUnder
  OpenTuring.Calculus.RelationEquations.Guarded.Templates.admissible

end OpenTuring.Calculus.RelationEquations.Guarded
