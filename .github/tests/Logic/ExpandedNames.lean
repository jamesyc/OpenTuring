module
import OpenTuring.Logic.NameMap

set_option warningAsError true in
assert_not_imported Foundation OpenTuring.SetTheory.Square.FromClassModel OpenTuring.Logic.SetScope

open OpenTuring.Logic.Membership
open OpenTuring.Logic.FirstOrder.Expanded

universe u v w

-- Syntax symbols and semantic points may live in independent universes.
example {Name : Type u} {Point : Type v} (E G : Point → Point → Prop)
    (names : Name → Point) (label : Name) (env : Nat → Point) :
    eval E G names (.eq (.named label) (.variable 0)) env ↔ names label = env 0 := Iff.rfl

example {Name : Type u} {Other : Type w} {Point : Type v}
    (E G : Point → Point → Prop) (names : Other → Point) (f : Name → Other)
    (p : Formula Name) (env : Nat → Point) :
    eval E G names (p.mapNames f) env ↔ eval E G (names ∘ f) p env :=
  mapNames_eval E G p f names env

-- Zero arguments do not require an inhabitant of the name type.
example : Bound (applyTemplate (ScopedFormula.falsity : ScopedFormula 0)
    (Fin.elim0 : Fin 0 → ScopedArgument Empty 0)).formula 0 :=
  (applyTemplate _ _).bound

-- Template arity and target scope differ: two arguments may share a single variable.
example : Bound (applyTemplate (ScopedFormula.memAt (0 : Fin 2) 1)
    (fun _ => ScopedArgument.variable (0 : Fin 1) : Fin 2 → ScopedArgument Empty 1)).formula 1 :=
  (applyTemplate _ _).bound

-- The target scope is enforced even when the template arity is nonzero.
#check_failure (ScopedArgument.variable ⟨999, by decide⟩ : ScopedArgument Empty 1)

-- Raw instantiation is explicitly separate and permits arbitrary variable indices.
example : instantiateTemplate (ScopedFormula.eqAt (0 : Fin 1) 0)
    (fun _ => (.variable 999 : Argument Empty)) = .eq (.variable 999) (.variable 999) := rfl

-- Template arguments are supplied by level; de Bruijn indexing reverses them.
example (a b : ScopedArgument Nat 1) :
    (applyTemplate (ScopedFormula.memAt (0 : Fin 2) 1)
      (Fin.cases a (Fin.cases b (fun i => i.elim0)))).formula =
        .mem b.toArgument a.toArgument := rfl

example {Name : Type u} (a : ScopedArgument Name 3) :
    Bound (applyTemplate (ScopedFormula.eqAt (0 : Fin 1) 0) (fun _ => a)).formula 3 :=
  (applyTemplate _ _).bound
