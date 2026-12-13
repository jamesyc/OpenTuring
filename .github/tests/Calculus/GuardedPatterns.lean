module
import OpenTuring.Rewriting.Encoded.GuardedPattern

open OpenTuring.Rewriting

private def rule : GuardedPattern.Equation Bool :=
  (.capture true, .unary 17 (.capture false))

private def admitted (v : Bool → RawTerm) : Prop := v false = v true

example (values : Bool → RawTerm) (h : admitted values) :
    GuardedPattern.DerivesUnder admitted [rule]
      (values true) (.app 17 [values false]) :=
  .instanceOf (eq := rule) (by simp) values h

example (values : Bool → RawTerm) (p : GuardedPattern Bool) :
    (p.instantiate values).tokens = p.instructions.flatMap (PatternInstruction.substitute values) :=
  p.instantiate_instructions values
