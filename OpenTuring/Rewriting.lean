module
public import Std
@[expose] public section

namespace OpenTuring.Rewriting

/-- An application tree with an arbitrary natural-number label at each node. -/
inductive RawTerm where
  | app (tag : Nat) (children : List RawTerm)

namespace RawTerm

def fold {A : Type} (op : Nat → List A → A) : RawTerm → A
  | .app tag children => op tag (children.attach.map fun child => fold op child.val)
termination_by tree => sizeOf tree
decreasing_by
  have h := List.sizeOf_lt_of_mem child.property
  simp_wf
  omega

@[simp] theorem fold_app {A : Type} (op : Nat → List A → A) (tag : Nat) (children : List RawTerm) :
    fold op (.app tag children) = op tag (children.map (fold op)) := by
  unfold fold
  rw [List.attach_map_val]

end RawTerm

/-- A hole in a ground term. The two child lists record its siblings. -/
inductive RawContext where
  | hole
  | app (tag : Nat) (before : List RawTerm) (nested : RawContext) (after : List RawTerm)

def RawContext.fill (ctx : RawContext) (t : RawTerm) : RawTerm :=
  match ctx with
  | .hole => t
  | .app tag before nested after => .app tag (before ++ nested.fill t :: after)

def RawContext.compose (outer inner : RawContext) : RawContext :=
  match outer with
  | .hole => inner
  | .app tag before nested after => .app tag before (nested.compose inner) after

theorem RawContext.compose_fill (outer inner : RawContext) (t : RawTerm) :
    (outer.compose inner).fill t = outer.fill (inner.fill t) := by
  induction outer <;> simp only [RawContext.compose, RawContext.fill, *]

/-- Replacing a subtree by another with the same folded value preserves the
value of the enclosing tree for any interpretation of the node labels. -/
theorem RawContext.fold_fill_congr {A : Type} (ctx : RawContext) (op : Nat → List A → A)
    {s t : RawTerm} (h : s.fold op = t.fold op) :
    (ctx.fill s).fold op = (ctx.fill t).fold op := by
  induction ctx with
  | hole => exact h
  | app tag before nested after ih =>
    simp only [RawContext.fill, RawTerm.fold_app, List.map_append, List.map_cons, ih]

end OpenTuring.Rewriting
