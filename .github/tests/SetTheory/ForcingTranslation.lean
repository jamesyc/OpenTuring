module
import OpenTuring.SetTheory.Forcing.ForcingTranslation

set_option warningAsError true in
assert_not_imported OpenTuring.SetTheory.Forcing.ClassForcing
set_option warningAsError true in
assert_not_imported OpenTuring.Theory.ZF.Axioms

open OpenTuring.Logic.FirstOrder OpenTuring.SetTheory.Forcing

example {V : Type u} {semantics : Semantics V} (language : Language semantics)
    (p : Expanded.Fragment V) {n : Nat} (scope : p.bound n) :
    Expanded.Bound (language.translation p) (n + 1) :=
  language.translation_scope p scope

example {V : Type u} {semantics : Semantics V} (language : Language semantics)
    (p : Expanded.Fragment V) (condition : V) (env : Nat → V) :
    Expanded.eval semantics.mem (fun _ _ => False) id (language.translation p)
      (OpenTuring.Logic.Membership.pushValue env condition) ↔ semantics.Forces p condition env :=
  language.translation_eval p condition env

-- Equality refines a condition only by itself. The edge reads membership.
private def semantics {V : Type u} (E : V → V → Prop) : Semantics V where
  mem := E
  refines := Eq
  edge := fun _ => E

private def language {V : Type u} (E : V → V → Prop) : Language (semantics E) where
  refines := .eq (.variable 0) (.variable 1)
  refines_scope := ⟨Nat.zero_lt_succ 1, Nat.lt_succ_self 1⟩
  refines_eval := fun _ => Iff.rfl
  edge := .mem (.variable 1) (.variable 2)
  edge_scope := ⟨Nat.succ_lt_succ (Nat.zero_lt_succ 1), Nat.lt_succ_self 2⟩
  edge_eval := fun _ => Iff.rfl

example {V : Type u} (E : V → V → Prop) (p : Expanded.Fragment V)
    {n : Nat} (scope : p.bound n) (condition : V) (env : Nat → V) :
    Expanded.Bound ((language E).translation p) (n + 1) ∧
    (Expanded.eval E (fun _ _ => False) id ((language E).translation p)
      (OpenTuring.Logic.Membership.pushValue env condition) ↔ (semantics E).Forces p condition env) :=
  ⟨(language E).translation_scope p scope, (language E).translation_eval p condition env⟩
