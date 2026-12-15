module
import OpenTuring.Theory.NFU.Infinity

/-! Internal NFU Infinity from Boolean application, independently of CS. -/
set_option warningAsError true

assert_not_imported OpenTuring.SetTheory.Cantorian.Sentence OpenTuring.SetTheory.Cantorian.Extension
assert_not_imported OpenTuring.Theory.NF.CantorianSets OpenTuring.Theory.NFU.ApplicativeCantorian
assert_not_imported OpenTuring.Theory.NF.Infinity OpenTuring.Theory.ZF.Axioms
assert_not_imported Foundation.FirstOrder.Arithmetic.Basic Mathlib.Data.Set.Basic

open OpenTuring.Calculus.Applicative.Splitting
open OpenTuring.Calculus.Applicative.Stratified
open OpenTuring.SetTheory.Applicative.BooleanMembership
open OpenTuring.SetTheory.Membership
open OpenTuring.Theory.NFU

example {A : Type u} {s : Signature A} (ctx : BooleanContext s) :
    AdjunctionInfinity (Membership ctx) := applicative_infinity ctx

#print axioms OpenTuring.Theory.NFU.FunctionModel.doubleSingleton_function_bound
#print axioms OpenTuring.Theory.NFU.SetModel.terminal_tower_of_not_infinity
#print axioms OpenTuring.Theory.NFU.applicative_infinity
