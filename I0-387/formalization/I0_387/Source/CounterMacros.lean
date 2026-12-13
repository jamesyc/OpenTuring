module
public import OpenTuring.RegisterMachine.Observable
public import I0_387.MacroProgram
public import OpenTuring.Encoding.Pairing.Cantor


/-! Trace semantics for the finite loop layouts inside a word operator.
The inductions quantify over arbitrary natural counters and preserve every
register outside the three named by a layout. -/
@[expose] public section
namespace I0_387.Source.CounterMacros
open OpenTuring.RegisterMachine.Observable OpenTuring.Encoding.Pairing.Cantor

inductive Runs (p : Program Nat Nat) : Nat → (Store Nat) → Nat → (Store Nat) → Prop
  | refl (x s) : Runs p x s x s
  | step {x s y t op} (row : p x = some op) (move : nextState op s = some (y,t)) : Runs p x s y t
  | trans {x s y t z u} : Runs p x s y t → Runs p y t z u → Runs p x s z u

inductive Key where | a | b | c deriving DecidableEq
structure Triple where
  a : Nat
  b : Nat
  c : Nat
  deriving Repr, DecidableEq

def Triple.get (v : Triple) : Key → Nat
  | .a => v.a | .b => v.b | .c => v.c

def Triple.set (v : Triple) (k : Key) (n : Nat) : Triple :=
  match k with | .a => {v with a := n} | .b => {v with b := n} | .c => {v with c := n}

structure Slots extends Triple where
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

def embed (m : Slots) (s : (Store Nat)) (v : Triple) : (Store Nat) := fun i =>
  if i = m.a then v.a else if i = m.b then v.b else if i = m.c then v.c else s i

private theorem read_embed (m : Slots) (s : (Store Nat)) (v : Triple) (k : Key) :
    embed m s v (m.get k) = v.get k := by
  cases k <;> simp [embed, Triple.get, m.ab.symm, m.ac.symm, m.bc.symm]

private theorem write_embed (m : Slots) (s : (Store Nat)) (v : Triple) (k : Key) (n : Nat) :
    OpenTuring.Store.set (embed m s v) (m.get k) n = embed m s (v.set k n) := by
  funext i
  cases k <;> by_cases ha : i = m.a <;> by_cases hb : i = m.b <;> by_cases hc : i = m.c <;>
    simp_all [embed, OpenTuring.Store.set, Triple.set, Triple.get, m.ab, m.ac, m.bc, m.ab.symm, m.ac.symm, m.bc.symm]

def Moves (p : Program Nat Nat) (m : Slots) (x : Nat) (v : Triple) (y : Nat) (w : Triple) :=
  ∀ s, Runs p x (embed m s v) y (embed m s w)

theorem Moves.trans {p m x y z v w t} (f : Moves p m x v y w) (g : Moves p m y w z t) :
    Moves p m x v z t := fun s => (f s).trans (g s)

variable {p : Program Nat Nat} {m : Slots}

private theorem inc {x y} (k : Key) (v : Triple) (row : p x = some (.inc (m.get k) y)) :
    Moves p m x v y (v.set k (v.get k + 1)) := by
  intro s
  exact .step row (by simp [nextState, read_embed, write_embed])

private theorem take {x y z} (k : Key) (v : Triple) (row : p x = some (.dec (m.get k) z y))
    (pos : v.get k ≠ 0) : Moves p m x v y (v.set k (v.get k - 1)) := by
  intro s
  exact .step row (by simp [nextState, read_embed, write_embed, pos])

private theorem skip {x y z} (k : Key) (v : Triple) (row : p x = some (.dec (m.get k) z y))
    (zero : v.get k = 0) : Moves p m x v z v := by
  intro s
  exact .step row (by simp [nextState, read_embed, zero])

/-- The transfer between the inputs in the pairing loop. -/
private theorem transferAB {x bump exit} (debit : p x = some (.dec m.a exit bump))
    (credit : p bump = some (.inc m.b x)) (a b c : Nat) :
    Moves p m x ⟨a,b,c⟩ exit ⟨0,b+a,c⟩ := by
  induction a generalizing b with
  | zero => exact skip .a _ debit rfl
  | succ a ih =>
    have paid := take .a ⟨a+1,b,c⟩ debit (Nat.succ_ne_zero a)
    have up := inc .b ⟨a,b,c⟩ credit
    simpa only [Nat.add_succ, Nat.succ_add] using (paid.trans up).trans (ih (b+1))

/-- The first phase gathers the second input into the first and the output. -/
private theorem gather {x incA incC exit} (debit : p x = some (.dec m.b exit incA))
    (fst : p incA = some (.inc m.a incC)) (snd : p incC = some (.inc m.c x)) (a b c : Nat) :
    Moves p m x ⟨a,b,c⟩ exit ⟨a+b,0,c+b⟩ := by
  induction b generalizing a c with
  | zero => exact skip .b _ debit rfl
  | succ b ih =>
    have one := take .b ⟨a,b+1,c⟩ debit (Nat.succ_ne_zero b)
    have two := inc .a ⟨a,b,c⟩ fst
    have three := inc .c ⟨a+1,b,c⟩ snd
    simpa only [Nat.add_succ, Nat.succ_add] using ((one.trans two).trans three).trans (ih (a+1) (c+1))

/-- Positive and zero successors of the seven local rows emitted by `pairing`. -/
structure PairLayout (p : Program Nat Nat) (m : Slots) (entry exit : Nat) where
  first : Nat
  second : Nat
  test : Nat
  move : Nat
  credit : Nat
  finish : Nat
  debit : p entry = some (.dec m.b test first)
  incA : p first = some (.inc m.a second)
  incC : p second = some (.inc m.c entry)
  guard : p test = some (.dec m.a exit move)
  transfer : p move = some (.dec m.a finish credit)
  back : p credit = some (.inc m.b move)
  bump : p finish = some (.inc m.c entry)

theorem PairLayout.run {entry exit} (r : PairLayout p m entry exit) (a b c : Nat) :
    Moves p m entry ⟨a,b,c⟩ exit ⟨0,0,c + pair a b⟩ := by
  generalize total : a+b = n
  induction n generalizing a b c with
  | zero =>
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst a; subst b
    exact (gather r.debit r.incA r.incC 0 0 c).trans (skip .a _ r.guard rfl)
  | succ n ih =>
    have g := gather r.debit r.incA r.incC a b c
    rw [total] at g
    have d := take .a ⟨n+1,0,c+b⟩ r.guard (Nat.succ_ne_zero n)
    have t := transferAB r.transfer r.back n 0 (c+b)
    have i := inc .c ⟨0,n,c+b⟩ r.bump
    have again := ih 0 n (c+b+1) (Nat.zero_add n)
    rw [Nat.zero_add] at t
    have done := (((g.trans d).trans t).trans i).trans again
    have align : c+b+1+pair 0 n = c+pair a b := by
      simp only [pair_as_triangle, total, Nat.zero_add, triangle]; omega
    rw [align] at done
    exact done

private theorem transferCB {x up exit} (d : p x = some (.dec m.c exit up))
    (i : p up = some (.inc m.b x)) (a b c : Nat) : Moves p m x ⟨a,b,c⟩ exit ⟨a,b+c,0⟩ := by
  induction c generalizing b with
  | zero => exact skip .c _ d rfl
  | succ c ih =>
    have spent := take .c ⟨a,b,c+1⟩ d (Nat.succ_ne_zero c)
    have credit := inc .b ⟨a,b,c⟩ i
    simpa only [Nat.add_succ, Nat.succ_add] using (spent.trans credit).trans (ih (b+1))

structure SplitLayout (p : Program Nat Nat) (m : Slots) (entry exit : Nat) where
  first : Nat
  test : Nat
  wrap : Nat
  credit : Nat
  debit : p entry = some (.dec m.a exit first)
  incC : p first = some (.inc m.c test)
  testB : p test = some (.dec m.b wrap entry)
  detach : p wrap = some (.dec m.c entry credit)
  back : p credit = some (.inc m.b wrap)

/-- The split loop works even if the two scratch registers are nonempty. -/
theorem SplitLayout.run {entry exit} (r : SplitLayout p m entry exit) (n b c : Nat) :
    let v := OpenTuring.Encoding.Pairing.Cantor.unpair (pair b c + n)
    Moves p m entry ⟨n,b,c⟩ exit ⟨0,v.1,v.2⟩ := by
  dsimp only
  induction n generalizing b c with
  | zero => simpa only [Nat.add_zero, unpair_pair] using (skip .a ⟨0,b,c⟩ r.debit rfl)
  | succ n ih =>
    have pull := take .a ⟨n+1,b,c⟩ r.debit (Nat.succ_ne_zero n)
    have bump := inc .c ⟨n,b,c⟩ r.incC
    have same : pair (advance (b,c)).1 (advance (b,c)).2 + n = pair b c + (n+1) := by
      rw [pair_advance]; change pair b c + 1 + n = pair b c + (n+1); omega
    rw [← same]
    cases b with
    | zero =>
      have empty := skip .b ⟨n,0,c+1⟩ r.testB rfl
      have move := transferCB r.detach r.back n 0 (c+1)
      rw [Nat.zero_add] at move
      exact (((pull.trans bump).trans empty).trans move).trans (ih (c+1) 0)
    | succ b =>
      have debit := take .b ⟨n,b+1,c+1⟩ r.testB (Nat.succ_ne_zero b)
      exact ((pull.trans bump).trans debit).trans (ih b (c+1))

end I0_387.Source.CounterMacros
