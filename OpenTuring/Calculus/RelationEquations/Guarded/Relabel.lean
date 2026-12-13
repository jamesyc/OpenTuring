module
public import OpenTuring.Calculus.RelationEquations.Guarded.Signature
public import Mathlib.Logic.Equiv.Defs

/-! Relabel operators independently at each arity in guarded ground derivations. -/
@[expose] public section

namespace OpenTuring.Calculus.RelationEquations.Guarded.Relabel

open OpenTuring.Rewriting OpenTuring.Encoding.Words
open OpenTuring.Calculus.RelationEquations.Guarded.Templates

variable (rename : Nat → Nat → Nat)

def term (t : RawTerm) : RawTerm := t.fold fun k xs => .app (rename xs.length k) xs

@[simp] theorem term_app (k : Nat) (xs : List RawTerm) :
    term rename (.app k xs) = .app (rename xs.length k) (xs.map (term rename)) := by
  simp only [term, RawTerm.fold_app, List.length_map]
  rfl

def token (t : Token) : Token := ⟨t.arity, rename t.arity t.tag⟩

theorem term_tokens (t : RawTerm) : (term rename t).tokens = t.tokens.map (token rename) := by
  obtain ⟨k,xs⟩ := t
  simp only [term_app, RawTerm.tokens_app, List.length_map, List.map_cons, token, List.map_flatMap,
    List.flatMap_map]
  congr 1
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro x hx
  exact term_tokens x
termination_by sizeOf t
decreasing_by have := List.sizeOf_lt_of_mem hx; simp_wf; omega

theorem guarded_iff (guard : ∀ a k, 3 ≤ rename a k ↔ 3 ≤ k) (t : RawTerm) :
    Guarded (term rename t) ↔ Guarded t := by
  unfold Guarded
  rw [term_tokens]
  simp only [List.forall_mem_map, token, guard]

def pattern (rename : Nat → Nat → Nat) : Pattern → Pattern
  | .capture i => .capture i
  | .constant k => .constant (rename 0 k)
  | .unary k a => .unary (rename 1 k) (pattern rename a)
  | .binary k a b => .binary (rename 2 k) (pattern rename a) (pattern rename b)

theorem instantiate_relabel (p : Pattern) (v : Fin 4 → RawTerm) :
    term rename (p.instantiate v) = (pattern rename p).instantiate (term rename ∘ v) := by
  induction p <;> simp [OpenTuring.Rewriting.GuardedPattern.instantiate, pattern, *]

def context (rename : Nat → Nat → Nat) : RawContext → RawContext
  | .hole => .hole
  | .app k before nested after =>
    .app (rename (before.length + (after.length + 1)) k) (before.map (term rename))
      (context rename nested) (after.map (term rename))

theorem term_fill (c : RawContext) (s : RawTerm) :
    term rename (c.fill s) = (context rename c).fill (term rename s) := by
  induction c <;> simp [context, RawContext.fill, *]

def equation (e : Equation) : Equation := (pattern rename e.1, pattern rename e.2)

/-- Relabel a derivation using a map that preserves the tag guard. -/
theorem map_derivation (guard : ∀ a k, 3 ≤ k → 3 ≤ rename a k)
    {rules s t} (h : DerivesFrom rules s t) :
    DerivesFrom (rules.map (equation rename)) (term rename s) (term rename t) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ a b => exact .trans a b
  | instanceOf mem v safe =>
    rw [instantiate_relabel, instantiate_relabel]
    apply OpenTuring.Rewriting.GuardedPattern.DerivesUnder.instanceOf (List.mem_map_of_mem (f := equation rename) mem) (term rename ∘ v)
    intro tok member
    rw [Function.comp_apply, term_tokens] at member
    obtain ⟨original, inside, rfl⟩ := List.mem_map.mp member
    exact guard _ _ (safe _ inside)
  | context c _ ih =>
    rw [term_fill, term_fill]
    exact .context _ ih

variable {rename} {undo : Nat → Nat → Nat}

theorem term_inverse (inv : ∀ a k, undo a (rename a k) = k) (t : RawTerm) :
    term undo (term rename t) = t := by
  obtain ⟨k,xs⟩ := t
  simp only [term_app, List.length_map, inv, List.map_map]
  congr 1
  exact List.map_congr_left (l := xs) (g := id) (fun x hx => term_inverse inv x) |>.trans (List.map_id _)
termination_by sizeOf t
decreasing_by have h := List.sizeOf_lt_of_mem hx; simp_wf; omega

theorem pattern_inverse (inv : ∀ a k, undo a (rename a k) = k) (p : Pattern) :
    pattern undo (pattern rename p) = p := by
  induction p <;> simp [pattern, *]

/-- Permuting the tags within each arity preserves and reflects derivability. -/
theorem derives_iff (perm : Nat → Equiv.Perm Nat)
    (guard : ∀ a k, 3 ≤ perm a k ↔ 3 ≤ k) (rules : List Equation) (s t : RawTerm) :
    DerivesFrom (rules.map (equation fun a => perm a)) (term (fun a => perm a) s)
      (term (fun a => perm a) t) ↔ DerivesFrom rules s t := by
  let back := fun a => (perm a).symm.toFun
  have inv : ∀ a k, back a (perm a k) = k := fun a k => (perm a).symm_apply_apply k
  have preserves : ∀ a k, 3 ≤ k → 3 ≤ back a k := by
    intro a k hk
    exact (guard a _).mp (by simpa [back] using hk)
  have eqn : equation back ∘ equation (fun a => perm a) = id := by
    funext ⟨l,r⟩
    simp [equation, pattern_inverse inv]
  exact ⟨fun d => by
    simpa only [List.map_map, eqn, List.map_id, term_inverse inv] using map_derivation back preserves d,
    map_derivation _ (fun a k => (guard a k).mpr)⟩

end OpenTuring.Calculus.RelationEquations.Guarded.Relabel
