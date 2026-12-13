module
public import OpenTuring.Calculus.RelationEquations.Guarded.Algebra
@[expose] public section

namespace OpenTuring.Equational

open OpenTuring.Rewriting

/-- An equivalence on raw terms preserved by every one-hole context. -/
structure TermCongruence extends Setoid RawTerm where
  context (ctx : RawContext) {s t} : r s t → r (ctx.fill s) (ctx.fill t)

namespace TermCongruence

abbrev Classes (c : TermCongruence) := Quotient c.toSetoid

def classOf (c : TermCongruence) (t : RawTerm) : c.Classes := Quotient.mk c.toSetoid t

theorem class_eq_iff (c : TermCongruence) {s t : RawTerm} : c.classOf s = c.classOf t ↔ c.r s t :=
  ⟨Quotient.exact (s := c.toSetoid), Quotient.sound (s := c.toSetoid)⟩

structure Application (c : TermCongruence) (tag : Nat) where
  run : List RawTerm → Classes c
  congr {left right : List RawTerm} :
    (∀ rest, c.r (.app tag (left ++ rest)) (.app tag (right ++ rest))) → run left = run right

def application {c : TermCongruence} (tag : Nat) : List (Classes c) → Application c tag
  | [] => ⟨fun before => classOf c (.app tag before), fun related =>
    (class_eq_iff c).mpr (by simpa only [List.append_nil] using related [])⟩
  | value :: values =>
    let tail := application (c := c) tag values
    let extend (before : List RawTerm) :=
      Quotient.liftOn value (fun t => tail.run (before ++ [t])) fun s t related =>
        tail.congr fun rest => by
          simpa only [RawContext.fill, List.append_assoc, List.singleton_append] using
            (c.context (.app tag before .hole rest) related)
    ⟨extend, by
      intro left right related
      induction value using Quotient.inductionOn with
      | _ representative =>
        change tail.run (left ++ [representative]) = tail.run (right ++ [representative])
        apply tail.congr
        intro rest
        simpa only [List.append_assoc, List.singleton_append] using related ([representative] ++ rest)⟩

def applyApp {c : TermCongruence} (tag : Nat) (args : List (Classes c)) (before : List RawTerm) : Classes c :=
  (application (c := c) tag args).run before

theorem applyApp_map (c : TermCongruence) (tag : Nat) (children before : List RawTerm) :
    applyApp (c := c) tag (children.map (classOf c)) before = classOf c (.app tag (before ++ children)) := by
  induction children generalizing before with
  | nil => simp only [applyApp, application, List.map_nil, List.append_nil]
  | cons i rest ih =>
    change applyApp (c := c) tag (rest.map (classOf c)) (before ++ [i]) = _
    simpa only [List.append_assoc, List.singleton_append] using ih (before ++ [i])

/-- Interpret each operator on equivalence classes of raw terms. -/
def termAlgebra (c : TermCongruence) : NativeAlgebra (Classes c) :=
  .ofOperation fun tag args => applyApp (c := c) tag args []

theorem operation_termAlgebra (c : TermCongruence) (tag : Nat) (args : List (Classes c)) :
    (termAlgebra c).operation tag args = applyApp (c := c) tag args [] :=
  NativeAlgebra.operation_ofOperation (fun i ts => applyApp (c := c) i ts []) tag args

theorem evalRaw_termAlgebra (c : TermCongruence) (t : RawTerm) : (termAlgebra c).evalRaw t = classOf c t := by
  obtain ⟨tag, children⟩ := t
  simp only [NativeAlgebra.evalRaw, RawTerm.fold_app, operation_termAlgebra]
  have same : List.map (RawTerm.fold (termAlgebra c).operation) children = children.map (classOf c) := by
    apply List.map_congr_left
    intro child mem
    exact evalRaw_termAlgebra c child
  rw [same, applyApp_map, List.nil_append]
termination_by sizeOf t
decreasing_by have h := List.sizeOf_lt_of_mem mem; simp_wf; omega

end TermCongruence
end OpenTuring.Equational
