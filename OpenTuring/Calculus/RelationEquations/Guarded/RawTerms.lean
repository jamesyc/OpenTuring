module

public import OpenTuring.Rewriting.Encoded.TermWords
public import OpenTuring.Calculus.RelationEquations.Guarded.WordCode

/-! Interpreting raw trees in the fixed equational signature. -/

@[expose] public section

open OpenTuring.Encoding.Words OpenTuring.Calculus.RelationEquations

open OpenTuring.Rewriting

namespace OpenTuring.Calculus.RelationEquations.Guarded

/-- Unknown tags are interpreted as the constant top operation. This
extension leaves every original operation and axiom intact. -/
def operation {A : Type} (M : Algebra A) (tag : Nat) (args : List A) : A :=
  match args with
  | [] =>
    match tag with
    | 0 => M.constant .J
    | 1 => M.constant .D
    | 2 => M.constant .T
    | 3 => M.constant .S
    | 5 => M.constant .E
    | 6 => M.constant .I
    | _ => M.constant .U
  | [x] =>
    match tag with
    | 0 => M.neg x
    | 1 => M.choice x
    | 2 => M.localRel x
    | 3 => M.converse x
    | _ => M.constant .U
  | [x, y] =>
    match tag with
    | 0 => M.nand x y
    | 1 => M.product x y
    | _ => M.constant .U
  | [x, y, z] =>
    if tag = 0 then M.node x y z else M.constant .U
  | _ => M.constant .U

def evaluate {A : Type} (M : Algebra A) (t : RawTerm) : A := t.fold (operation M)

@[simp] theorem evaluate_app {A : Type} (M : Algebra A) (tag : Nat) (children : List RawTerm) :
    evaluate M (.app tag children) = operation M tag (children.map (evaluate M)) :=
  RawTerm.fold_app _ _ _

end OpenTuring.Calculus.RelationEquations.Guarded

namespace OpenTuring.Calculus.RelationEquations

def Term.toRaw {V : Type} (substitution : V → RawTerm) : Term V → RawTerm
  | .var v => substitution v
  | .const c => .app c.tag []
  | .neg x => .app 0 [x.toRaw substitution]
  | .choice x => .app 1 [x.toRaw substitution]
  | .localRel x => .app 2 [x.toRaw substitution]
  | .converse x => .app 3 [x.toRaw substitution]
  | .nand x y => .app 0 [x.toRaw substitution, y.toRaw substitution]
  | .product x y => .app 1 [x.toRaw substitution, y.toRaw substitution]
  | .node x y z => .app 0 [x.toRaw substitution, y.toRaw substitution, z.toRaw substitution]

theorem Term.evaluate_toRaw {A V : Type} (M : Algebra A) (substitution : V → RawTerm) (t : Term V) :
    Guarded.evaluate M (t.toRaw substitution) = M.eval (fun v => Guarded.evaluate M (substitution v)) t := by
  induction t <;> simp only [Term.toRaw, Guarded.evaluate_app, List.map_cons, List.map_nil,
    Algebra.eval, Guarded.operation, ↓reduceIte, *]
  case const c => cases c <;> rfl

private theorem fuse_emitted {V : Type} (t : Term V) (v : V → List Token)
    (base tail : List Token) : t.emit v base ++ tail = t.emit v (base ++ tail) :=
  (t.emit_append v base tail).symm

theorem Term.tokens_toRaw_append {V : Type} (substitution : V → RawTerm) (t : Term V)
    (tail : List Token) :
    (t.toRaw substitution).tokens ++ tail = t.emit (fun v => (substitution v).tokens) tail := by
  induction t generalizing tail <;> simp only [Term.toRaw, RawTerm.tokens_app, List.length_nil,
    List.length_cons, List.flatMap_cons, List.flatMap_nil, List.nil_append,
    List.cons_append, Term.emit, Nat.zero_add, fuse_emitted, *]

theorem Term.tokens_toRaw {V : Type} (substitution : V → RawTerm) (t : Term V) :
    (t.toRaw substitution).tokens = t.emit (fun v => (substitution v).tokens) [] := by
  simpa only [List.append_nil] using t.tokens_toRaw_append substitution []

end OpenTuring.Calculus.RelationEquations
