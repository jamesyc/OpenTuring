module
public import OpenTuring.Calculus.Detachment

/-! A source command language for enumerating numerical row systems.

The interface is a family of retained row lists with a fixed rank-zero
width. Proof compilation uses administrative implication headers to save,
reset and promote values. The semantics are on ordinary lists; linking a
register or tape implementation remains a client simulation theorem.
-/
@[expose] public section

namespace OpenTuring.Search.ProofCommands

open OpenTuring.Calculus.Detachment

structure Rows where
  values : Nat → Nat → Nat → List Nat
  zeroWidth : Nat
  zero_length : ∀ b c, (values 0 b c).length = zeroWidth

def Rows.generate (rows : Rows) (cache parameter : Nat) : Nat → List Nat
  | 0 => rows.values 0 parameter (cache + 1)
  | rank + 1 => rows.generate (cache + 1) parameter rank ++ rows.values (rank + 1) parameter (cache + 1)

def Rows.Basis (rows : Rows) (n : Nat) : Prop :=
  n = 0 ∨ ∃ a b c, 0 < c ∧ n ∈ rows.values a b c

abbrev Rows.Derives (rows : Rows) (imp : Nat → Nat → Nat) := Derived imp rows.Basis

structure State where
  top : Nat
  stack : List Nat
  cache : Nat
  parameter : Nat
  deriving DecidableEq, Repr

inductive Command where
  | pop (immediate : Nat)
  | compare (immediate : Nat)
  | emit (immediate rank : Nat)
  deriving DecidableEq, Repr

abbrev Word := List Command

def feed (top : Nat) (values : List Nat) : State :=
  ⟨top, values.tail, values.headD 0, 0⟩

def step (rows : Rows) (imp : Nat → Nat → Nat) (s : State) : Command → State
  | .pop d => {feed s.top s.stack with parameter := s.parameter + d}
  | .compare d =>
    feed (if s.cache = imp s.top (s.parameter + d) then s.parameter + d else 0) s.stack
  | .emit d rank =>
    feed 0 (rows.generate s.cache (s.parameter + d) rank ++ imp 0 s.cache :: s.top :: s.stack)

def run (rows : Rows) (imp : Nat → Nat → Nat) : State → Word → State
  | s, [] => s
  | s, command :: word => run rows imp (step rows imp s command) word

variable (rows : Rows) (imp : Nat → Nat → Nat)

@[simp] theorem run_append (s : State) (xs ys : Word) :
    run rows imp s (xs ++ ys) = run rows imp (run rows imp s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons command commands ih => exact ih _

def pops (n : Nat) : Word := List.replicate n (.pop 0)

theorem discard (top next : Nat) (front suffix : List Nat) :
    run rows imp (feed top (front ++ next :: suffix)) (pops front.length) =
      ⟨top, suffix, next, 0⟩ := by
  induction front with
  | nil => rfl
  | cons head front ih => exact ih

def sweep : Word := .emit 0 0 :: pops rows.zeroWidth

theorem sweep_run (top : Nat) (stack : List Nat) (cache parameter : Nat) :
    run rows imp ⟨top, stack, cache, parameter⟩ (sweep rows) =
      ⟨0, top :: stack, imp 0 cache, 0⟩ := by
  change run rows imp
    (feed 0 (rows.values 0 (parameter + 0) (cache + 1) ++ imp 0 cache :: top :: stack))
    (pops rows.zeroWidth) = _
  rw [← rows.zero_length (parameter + 0) (cache + 1)]
  exact discard rows imp 0 (imp 0 cache) _ _

def reset : Word := sweep rows ++ sweep rows ++ [.compare 0]
def promote (x : Nat) : Word := sweep rows ++ [.compare x]

theorem promote_run (top : Nat) (stack : List Nat) (cache parameter : Nat) :
    run rows imp ⟨top, stack, cache, parameter⟩ (promote rows cache) =
      ⟨cache, stack, top, 0⟩ := by
  rw [promote, run_append, sweep_run]
  simp only [run, step, Nat.zero_add, ite_true, feed, List.tail_cons, List.headD_cons]

theorem reset_run
    (injective : ∀ {a b c d}, imp a b = imp c d → a = c ∧ b = d)
    (nonzero : ∀ a b, imp a b ≠ 0)
    (top : Nat) (stack : List Nat) (cache parameter : Nat) :
    run rows imp ⟨top, stack, cache, parameter⟩ (reset rows) =
      ⟨0, top :: stack, 0, 0⟩ := by
  rw [reset, run_append, run_append, sweep_run, sweep_run]
  have mismatch : imp 0 (imp 0 cache) ≠ imp 0 0 :=
    fun h => nonzero 0 cache (injective h).2
  simp only [run, step, Nat.zero_add, ite_eq_right mismatch, feed,
    List.tail_cons, List.headD_cons]

theorem Rows.select {x a b : Nat} (cache offset : Nat)
    (h : x ∈ rows.values a b (cache + offset + 1)) :
    x ∈ rows.generate cache b (a + offset) := by
  induction offset generalizing cache with
  | zero =>
    cases a with
    | zero => exact h
    | succ a =>
      rw [Nat.add_zero, Rows.generate]
      exact List.mem_append_right _ h
  | succ offset ih =>
    rw [Nat.add_succ, Rows.generate]
    apply List.mem_append_left
    apply ih
    rwa [show cache + 1 + offset + 1 = cache + (offset + 1) + 1 by omega]

private theorem split_at_member {x : Nat} {xs : List Nat} (h : x ∈ xs) :
    ∃ before after, xs = before ++ x :: after := by
  induction xs with
  | nil => simp at h
  | cons head tail ih =>
    rcases List.mem_cons.mp h with rfl | ht
    · exact ⟨[], tail, rfl⟩
    · obtain ⟨before, after, eq⟩ := ih ht
      exact ⟨head :: before, after, by rw [eq]; rfl⟩

def Builds (n : Nat) : Prop :=
  ∃ word : Word, ∀ top stack cache parameter,
    run rows imp ⟨top, stack, cache, parameter⟩ word = ⟨n, top :: stack, 0, 0⟩

/-- Every derivation compiles into a finite word valid above arbitrary data.
For detachment the implication is compiled before its antecedent. -/
theorem compile
    (injective : ∀ {a b c d}, imp a b = imp c d → a = c ∧ b = d)
    (nonzero : ∀ a b, imp a b ≠ 0)
    {n : Nat} (derivation : rows.Derives imp n) : Builds rows imp n := by
  induction derivation with
  | @base x h =>
    rcases h with rfl | ⟨a, b, c, hc, member⟩
    · exact ⟨reset rows, reset_run rows imp injective nonzero⟩
    · obtain ⟨offset, rfl⟩ : ∃ offset, c = offset + 1 := ⟨c - 1, by omega⟩
      have selected := Rows.select rows 0 offset (by simpa only [Nat.zero_add] using member)
      obtain ⟨before, after, eq⟩ := split_at_member selected
      refine ⟨reset rows ++ [.emit b (a + offset)] ++ pops before.length ++ promote rows x ++
        (.pop 0 :: pops (after ++ [imp 0 0]).length), ?_⟩
      intro top stack cache parameter
      rw [run_append, run_append, run_append, run_append,
        reset_run rows imp injective nonzero]
      change run rows imp (run rows imp (run rows imp
        (feed 0 (rows.generate 0 (0 + b) (a + offset) ++ imp 0 0 :: 0 :: top :: stack))
        (pops before.length)) (promote rows x)) _ = _
      rw [Nat.zero_add, eq, List.append_assoc, List.cons_append, discard, promote_run]
      have drop := discard rows imp x 0 (after ++ [imp 0 0]) (top :: stack)
      rw [List.append_assoc] at drop
      exact drop
  | @mp a b _ _ conditional antecedent =>
    obtain ⟨w, hw⟩ := conditional
    obtain ⟨v, hv⟩ := antecedent
    refine ⟨reset rows ++ w ++ v ++ [.pop 0, .compare b], ?_⟩
    intro top stack cache parameter
    rw [run_append, run_append, run_append, reset_run rows imp injective nonzero, hw, hv]
    simp only [run, step, feed, List.tail_cons, List.headD_cons, Nat.zero_add, ite_true]

def Good (P : Nat → Prop) (s : State) : Prop :=
  P s.top ∧ P s.cache ∧ ∀ x ∈ s.stack, P x

theorem good_feed {P : Nat → Prop} (zero : P 0) {top : Nat} {values : List Nat}
    (ht : P top) (hv : ∀ x ∈ values, P x) : Good P (feed top values) := by
  cases values with
  | nil => exact ⟨ht, zero, by simp [feed]⟩
  | cons x values =>
    exact ⟨ht, hv x List.mem_cons_self, fun y h => hv y (List.mem_cons_of_mem _ h)⟩

theorem Rows.generate_good {P : Nat → Prop}
    (valid : ∀ a b c, 0 < c → ∀ x ∈ rows.values a b c, P x)
    (cache parameter rank : Nat) : ∀ x ∈ rows.generate cache parameter rank, P x := by
  induction rank generalizing cache with
  | zero => exact valid 0 parameter (cache + 1) (Nat.zero_lt_succ _)
  | succ rank ih =>
    intro x hx
    rw [Rows.generate] at hx
    exact (List.mem_append.mp hx).elim (ih (cache + 1) x)
      (valid (rank + 1) parameter (cache + 1) (Nat.zero_lt_succ _) x)

theorem good_step {P : Nat → Prop} (zero : P 0)
    (header : ∀ {x}, P x → P (imp 0 x))
    (detach : ∀ {a b}, P (imp a b) → P a → P b)
    (valid : ∀ a b c, 0 < c → ∀ x ∈ rows.values a b c, P x)
    {s : State} (hs : Good P s) (command : Command) : Good P (step rows imp s command) := by
  obtain ⟨ht, hc, hstack⟩ := hs
  cases command with
  | pop d => exact good_feed zero ht hstack
  | compare d =>
    rw [step]
    apply good_feed zero ?_ hstack
    split
    · rename_i eq
      rw [eq] at hc
      exact detach hc ht
    · exact zero
  | emit d k =>
    rw [step]
    apply good_feed zero zero
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact Rows.generate_good rows valid _ _ _ x h
    · rcases List.mem_cons.mp h with rfl | h
      · exact header hc
      · rcases List.mem_cons.mp h with rfl | h
        · exact ht
        · exact hstack x h

theorem good_run {P : Nat → Prop} (zero : P 0)
    (header : ∀ {x}, P x → P (imp 0 x))
    (detach : ∀ {a b}, P (imp a b) → P a → P b)
    (valid : ∀ a b c, 0 < c → ∀ x ∈ rows.values a b c, P x)
    {s : State} (hs : Good P s) (word : Word) : Good P (run rows imp s word) := by
  induction word generalizing s with
  | nil => exact hs
  | cons command word ih => exact ih (good_step rows imp zero header detach valid hs command)

def Hit (goal : Nat) (s : State) (word : Word) : Prop :=
  ∃ front suffix immediate,
    word = front ++ (.pop immediate :: suffix) ∧ (run rows imp s front).cache = goal

theorem hit_sound {P : Nat → Prop} (zero : P 0)
    (header : ∀ {x}, P x → P (imp 0 x))
    (detach : ∀ {a b}, P (imp a b) → P a → P b)
    (valid : ∀ a b c, 0 < c → ∀ x ∈ rows.values a b c, P x)
    {s : State} (hs : Good P s) {goal : Nat} {word : Word}
    (hit : Hit rows imp goal s word) : P goal := by
  obtain ⟨front, _, _, _, observes⟩ := hit
  have h := (good_run rows imp zero header detach valid hs front).2.1
  rw [observes] at h
  exact h

theorem compiled_detects
    (injective : ∀ {a b c d}, imp a b = imp c d → a = c ∧ b = d)
    (nonzero : ∀ a b, imp a b ≠ 0)
    {goal : Nat} (derivation : rows.Derives imp goal) :
    ∃ word : Word, ∀ s, Hit rows imp goal s word := by
  obtain ⟨word, compiler⟩ := compile rows imp injective nonzero derivation
  refine ⟨word ++ sweep rows ++ [.pop 0, .pop 0], ?_⟩
  rintro ⟨top, stack, cache, parameter⟩
  refine ⟨(word ++ sweep rows) ++ [.pop 0], [], 0, by simp, ?_⟩
  rw [run_append, run_append, compiler, sweep_run]
  rfl

end OpenTuring.Search.ProofCommands
