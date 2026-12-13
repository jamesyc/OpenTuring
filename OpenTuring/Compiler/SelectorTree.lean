module

public import OpenTuring.Compiler.Dispatch

/-! Labelled selector trees with saturating dispatch and optional dictionary
forks that do not consume input. -/

@[expose] public section

namespace OpenTuring.Compiler.Source

inductive SelectorTree (Label : Type u) where
  | fail
  | leaf (label : Label)
  | arms (usesSuffix : Bool) (options : List (SelectorTree Label))
  deriving Inhabited

inductive SelectorSource | stream | dictionarySuffix

/-- Stream selection consumes an input. Dictionary selection reads the residual dictionary. -/
def SelectorTree.branch (source : SelectorSource) (options : List (SelectorTree Label)) : SelectorTree Label :=
  .arms (match source with | .stream => false | .dictionarySuffix => true) options

def SelectorTree.valid {Label : Type u} : Nat → SelectorTree Label → Bool
  | 0, _ => false
  | _ + 1, .fail => false
  | _ + 1, .leaf _ => true
  | fuel + 1, .arms _ options => !options.isEmpty && options.all (valid fuel)

inductive SelectorError where
  | fuelExhausted
  | rejected
  | emptyArms
  deriving DecidableEq, Repr

/-- Select a label or report the reason selection stopped. -/
def SelectorTree.run {Label : Type u} {W : Type v} (read : W → W × W)
    (atIndex : W → Nat → Bool) (afterA : Unit → W) :
    Nat → SelectorTree Label → W → Except SelectorError (Label × W)
  | 0, _, _ => .error .fuelExhausted
  | _ + 1, .fail, _ => .error .rejected
  | _ + 1, .leaf choice, word => .ok (choice, word)
  | fuel + 1, .arms usesSuffix options, word =>
    let (index, rest) := if usesSuffix then (afterA (), word) else read word
    match selectArm (atIndex index) 0 options with
    | none => .error .emptyArms
    | some child => run read atIndex afterA fuel child rest

@[simp] theorem SelectorTree.run_zero {Label : Type u} {W : Type v} (read : W → W × W)
    (atIndex : W → Nat → Bool) (afterA : Unit → W) (tree : SelectorTree Label) (word : W) :
    tree.run read atIndex afterA 0 word = .error .fuelExhausted := rfl

@[simp] theorem SelectorTree.run_fail {Label : Type u} {W : Type v} (read : W → W × W)
    (atIndex : W → Nat → Bool) (afterA : Unit → W) (fuel : Nat) (word : W) :
    (SelectorTree.fail : SelectorTree Label).run read atIndex afterA (fuel + 1) word = .error .rejected := rfl

@[simp] theorem SelectorTree.run_leaf {Label : Type u} {W : Type v} (read : W → W × W)
    (atIndex : W → Nat → Bool) (afterA : Unit → W) (fuel : Nat) (label : Label) (word : W) :
    (SelectorTree.leaf label).run read atIndex afterA (fuel + 1) word = .ok (label, word) := rfl

@[simp] theorem SelectorTree.run_arms {Label : Type u} {W : Type v} (read : W → W × W)
    (atIndex : W → Nat → Bool) (afterA : Unit → W) (fuel : Nat)
    (usesSuffix : Bool) (options : List (SelectorTree Label)) (word : W) :
    (SelectorTree.arms usesSuffix options).run read atIndex afterA (fuel + 1) word =
      let (index, rest) := if usesSuffix then (afterA (), word) else read word
      match selectArm (atIndex index) 0 options with
      | none => .error .emptyArms
      | some child => child.run read atIndex afterA fuel rest := rfl

/-- Every valid tree selects a label for every stream and dictionary value. -/
theorem SelectorTree.run_success {Label : Type u} {W : Type v} (read : W → W × W)
    (atIndex : W → Nat → Bool) (afterA : Unit → W) {fuel : Nat}
    {tree : SelectorTree Label} {word : W} (valid : tree.valid fuel = true) :
    ∃ result, tree.run read atIndex afterA fuel word = .ok result := by
  induction fuel generalizing tree word with
  | zero => simp [SelectorTree.valid] at valid
  | succ fuel ih =>
    cases tree with
    | fail => simp [SelectorTree.valid] at valid
    | leaf choice => exact ⟨(choice, word), rfl⟩
    | arms usesSuffix options =>
      change (!options.isEmpty && options.all (SelectorTree.valid fuel)) = true at valid
      obtain ⟨nonempty, all⟩ := Bool.and_eq_true_iff.mp valid
      rw [SelectorTree.run_arms]
      generalize h : (if usesSuffix then (afterA (), word) else read word) = split
      obtain ⟨index, rest⟩ := split
      have hasArm : options ≠ [] := by
        rintro rfl
        cases nonempty
      obtain ⟨child, chosen, mem⟩ := selectArm_exists (atIndex index) 0 options hasArm
      simpa only [chosen] using ih (word := rest) (List.all_eq_true.mp all _ mem)

/-- The residual cannot grow when the stream reader only removes fields. -/
theorem SelectorTree.run_tail_le {Label : Type u} (read : Nat → Nat × Nat) (atIndex : Nat → Nat → Bool)
    (afterA : Unit → Nat) (read_le : ∀ n, (read n).2 ≤ n)
    {fuel : Nat} {tree : SelectorTree Label} {word : Nat} {choice : Label} {tail : Nat}
    (selected : tree.run read atIndex afterA fuel word = .ok (choice, tail)) : tail ≤ word := by
  induction fuel generalizing tree word with
  | zero => simp [SelectorTree.run_zero] at selected
  | succ fuel ih =>
    cases tree with
    | fail => simp [SelectorTree.run_fail] at selected
    | leaf c =>
      cases selected
      exact Nat.le_refl _
    | arms usesSuffix options =>
      cases usesSuffix
      · simp only [SelectorTree.run_arms, Bool.false_eq_true, ite_false] at selected
        cases picked : selectArm (atIndex (read word).1) 0 options with
        | none => simp [picked] at selected
        | some child =>
          exact Nat.le_trans (ih (by simpa only [picked] using selected)) (read_le word)
      · simp only [SelectorTree.run_arms, ite_true] at selected
        cases picked : selectArm (atIndex (afterA ())) 0 options with
        | none => simp [picked] at selected
        | some child => exact ih (by simpa only [picked] using selected)

end OpenTuring.Compiler.Source
