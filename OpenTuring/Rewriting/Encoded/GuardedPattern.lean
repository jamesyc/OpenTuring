module

public import OpenTuring.Rewriting.Encoded.TermWords

@[expose] public section

namespace OpenTuring.Rewriting

open OpenTuring.Encoding.Words

/-- An instruction may draw its capture from any chosen index type. -/
inductive PatternInstruction (Capture : Type u) where
  | literal (token : Token)
  | capture (slot : Capture)
  | reverse
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

/-- Static templates use literal heads of arity at most two. Capture values are arbitrary raw terms. -/
inductive GuardedPattern (Capture : Type u) where
  | capture (slot : Capture)
  | constant (tag : Nat)
  | unary (tag : Nat) (arg : GuardedPattern Capture)
  | binary (tag : Nat) (left right : GuardedPattern Capture)

namespace PatternInstruction

variable {Capture : Type u}

@[simp] def substitute (values : Capture → RawTerm) : PatternInstruction Capture → List Token
  | .literal token => [token]
  | .capture slot => (values slot).tokens
  | .reverse => []

end PatternInstruction

namespace GuardedPattern

variable {Capture : Type u}

@[simp] def instructions : GuardedPattern Capture → List (PatternInstruction Capture)
  | .capture slot => [.capture slot]
  | .constant tag => [.literal ⟨0, tag⟩]
  | .unary tag arg => .literal ⟨1, tag⟩ :: arg.instructions
  | .binary tag left right => .literal ⟨2, tag⟩ :: (left.instructions ++ right.instructions)

@[simp] def instantiate (values : Capture → RawTerm) : GuardedPattern Capture → RawTerm
  | .capture slot => values slot
  | .constant tag => .app tag []
  | .unary tag arg => .app tag [arg.instantiate values]
  | .binary tag left right => .app tag [left.instantiate values, right.instantiate values]

theorem instantiate_instructions (values : Capture → RawTerm) (pattern : GuardedPattern Capture) :
    (pattern.instantiate values).tokens = pattern.instructions.flatMap (PatternInstruction.substitute values) := by
  induction pattern <;> simp_all

abbrev Equation (Capture : Type u) := GuardedPattern Capture × GuardedPattern Capture

/-- Ground closure for a chosen notion of admissible substitution. -/
inductive DerivesUnder (admissible : (Capture → RawTerm) → Prop) (rules : List (Equation Capture)) :
    RawTerm → RawTerm → Prop where
  | refl (t : RawTerm) : DerivesUnder admissible rules t t
  | symm {s t : RawTerm} : DerivesUnder admissible rules s t → DerivesUnder admissible rules t s
  | trans {r s t : RawTerm} :
      DerivesUnder admissible rules r s → DerivesUnder admissible rules s t → DerivesUnder admissible rules r t
  | instanceOf {eq : Equation Capture} (listed : eq ∈ rules) (values : Capture → RawTerm)
      (safe : admissible values) : DerivesUnder admissible rules (eq.1.instantiate values) (eq.2.instantiate values)
  | context (ctx : RawContext) {s t : RawTerm} :
      DerivesUnder admissible rules s t → DerivesUnder admissible rules (ctx.fill s) (ctx.fill t)

end GuardedPattern

end OpenTuring.Rewriting
