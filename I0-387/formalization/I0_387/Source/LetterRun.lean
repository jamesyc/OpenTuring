module
public import I0_387.Source.OperatorRows
import all Init.Data.Array.Set
import all Init.Data.Nat.Control
import all Init.Data.Char.Basic


/-! Contracts for the complete local code of every letter. One induction over
the debited counter proves all clear, transfer, duplicate, and scale loops. -/
@[expose] public section
namespace I0_387.Source.CounterMacros
open OpenTuring.RegisterMachine.Observable OpenTuring.Encoding.Pairing.Cantor

def bump (s : (Store Nat)) (r : Nat) := OpenTuring.Store.set s r (s r + 1)
def addList (s : (Store Nat)) (js : List Nat) : (Store Nat) := fun i => s i + js.count i

def consume (s : (Store Nat)) (r : Nat) (js : List Nat) : (Store Nat) := fun i =>
  if i = r then 0 else s i + js.count i * s r

def incrementsTo (p : Program Nat Nat) : List Nat → Nat → Option Nat
  | [], pc => some pc
  | j :: js, pc => do
    let .inc i next ← p pc | none
    if i == j then incrementsTo p js next else none

private theorem add_cons (s : (Store Nat)) (j : Nat) (js : List Nat) :
    addList (bump s j) js = addList s (j :: js) := by
  funext i
  by_cases h : i = j
  · subst i; simp [addList,bump,OpenTuring.Store.set]; omega
  · have hh : j ≠ i := Ne.symm h
    simp [addList,bump,OpenTuring.Store.set,h,hh]

theorem incrementsTo_sound {p pc endPC js} (ok : incrementsTo p js pc = some endPC) (s : (Store Nat)) :
    Runs p pc s endPC (addList s js) := by
  induction js generalizing pc s with
  | nil =>
    have eq : pc = endPC := Option.some.inj ok
    subst endPC
    have empty : addList s [] = s := by funext i; simp [addList]
    rw [empty]; exact .refl pc s
  | cons j js ih =>
    cases row : p pc with
    | none => simp [incrementsTo, row] at ok
    | some op =>
      cases op with
      | inc r next =>
        by_cases h : r = j <;> simp [incrementsTo,row,h] at ok
        subst j
        rw [← add_cons]
        exact (Runs.step row (by rfl : nextState (.inc r next) s = some (next,bump s r))).trans (ih ok _)
      | _ => simp [incrementsTo,row] at ok

def loopEnd (p : Program Nat Nat) (r : Nat) (js : List Nat) (pc : Nat) : Option Nat := do
  let .dec k no yes ← p pc | none
  if k == r && !(js.contains r) && incrementsTo p js yes == some pc then some no else none

private def frame (s : (Store Nat)) (r : Nat) (js : List Nat) (n k : Nat) : (Store Nat) := fun i =>
  if i = r then n else s i + js.count i * k

private theorem loop_run {p pc yes no r js} (row : p pc = some (.dec r no yes))
    (back : incrementsTo p js yes = some pc) (disjoint : r ∉ js) (s : (Store Nat)) (n k : Nat) :
    Runs p pc (frame s r js n k) no (frame s r js 0 (k+n)) := by
  induction n generalizing k with
  | zero => exact .step row (by simp [nextState, frame])
  | succ n ih =>
    let spent := frame s r js n k
    have debit : Runs p pc (frame s r js (n+1) k) yes spent := by
      apply Runs.step row
      have head : frame s r js (n+1) k r = n+1 := by simp [frame]
      simp only [nextState,head,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel]
      congr 2; funext i; by_cases h : i = r <;> simp [spent,frame,OpenTuring.Store.set,h]
    have filled : addList spent js = frame s r js n (k+1) := by
      funext i; by_cases h : i = r
      · subst i; simp [spent,frame,addList,List.count_eq_zero_of_not_mem disjoint]
      · simp [spent,frame,addList,h,Nat.mul_add,Nat.add_assoc]
    have move := incrementsTo_sound back spent
    rw [filled] at move
    simpa only [Nat.add_succ, Nat.succ_add] using (debit.trans move).trans (ih (k+1))

theorem loopEnd_sound {p r js pc y} (ok : loopEnd p r js pc = some y) (s : (Store Nat)) :
    Runs p pc s y (consume s r js) := by
  cases row : p pc with
  | none => simp [loopEnd,row] at ok
  | some instr =>
    cases instr with
    | dec k no yes =>
      simp [loopEnd,row] at ok
      obtain ⟨⟨⟨rfl,disjoint⟩,back⟩,rfl⟩ := ok
      have same : frame s k js (s k) 0 = s := by
          funext i; by_cases e : i = k <;> simp [frame,e]
      have result := loop_run row back disjoint s (s k) 0
      rw [same,Nat.zero_add] at result
      exact result
    | _ => simp [loopEnd,row] at ok

inductive Atom where
  | add (r : Nat)
  | loop (r : Nat) (credits : List Nat)
  | pair
  | split
  deriving DecidableEq, Repr

def Atom.effect (s : (Store Nat)) : Atom → (Store Nat)
  | .add r => bump s r
  | .loop r credits => consume s r credits
  | .pair => embed pairSlots s ⟨0,0,s 7 + OpenTuring.Encoding.Pairing.Cantor.pair (s 1) (s 6)⟩
  | .split => let q := OpenTuring.Encoding.Pairing.Cantor.unpair (OpenTuring.Encoding.Pairing.Cantor.pair (s 6) (s 7) + s 2)
              embed splitSlots s ⟨0,q.1,q.2⟩

def resolve (c : Char) (pc : Nat) : Atom → Option Nat
  | .add r => incrementsTo (code c) [r] pc
  | .loop r js => loopEnd (code c) r js pc
  | .pair => do
    let .dec _ e _ ← code c (pc+4) | none
    if pairRows c pc e then some e else none
  | .split => if splitRows c pc then some (pc-2) else none

private theorem embed_self (m : Slots) (s : (Store Nat)) :
    embed m s ⟨s m.a,s m.b,s m.c⟩ = s := by
  funext i; simp only [embed]; split <;> rename_i h
  · rw [h]
  · split <;> rename_i k
    · rw [k]
    · split <;> simp_all

theorem resolve_sound {c pc op y} (ok : resolve c pc op = some y) (s : (Store Nat)) :
    Runs (code c) pc s y (op.effect s) := by
  cases op with
  | add r =>
    have move := incrementsTo_sound ok s
    have same : addList s [r] = bump s r := by
      funext i; by_cases h : i = r
      · subst i; simp [addList,bump,OpenTuring.Store.set]
      · have hh := Ne.symm h; simp [addList,bump,OpenTuring.Store.set,h,hh]
    simpa only [same,Atom.effect] using move
  | loop r js => exact loopEnd_sound ok s
  | pair =>
    cases row : code c (pc+4) with
    | none => simp [resolve,row] at ok
    | some instr =>
      cases instr with
      | dec j e p =>
        by_cases h : pairRows c pc e <;> simp [resolve,row,h] at ok
        subst y
        obtain ⟨r₀,r₁,r₂,r₃,r₄,r₅,r₆⟩ := h
        let layout : PairLayout (code c) pairSlots pc e :=
          ⟨pc+6,pc+5,pc+4,pc+2,pc+3,pc+1,r₀,r₁,r₂,r₃,r₄,r₅,r₆⟩
        have run := layout.run (s 1) (s 6) (s 7) s
        rw [show embed pairSlots s ⟨s 1,s 6,s 7⟩ = s from embed_self pairSlots s] at run
        exact run
      | _ => simp [resolve,row] at ok
  | split =>
    by_cases h : splitRows c pc <;> simp [resolve,h] at ok
    subst y
    obtain ⟨r₀,r₁,r₂,r₃,r₄⟩ := h
    let layout : SplitLayout (code c) splitSlots pc (pc-2) :=
      ⟨pc+4,pc+3,pc+1,pc+2,r₀,r₁,r₂,r₃,r₄⟩
    have run := layout.run (s 2) (s 6) (s 7) s
    rw [show embed splitSlots s ⟨s 2,s 6,s 7⟩ = s from embed_self splitSlots s] at run
    exact run


inductive Glyph where
  | add (r : Nat) | clear (r : Nat) | param (r : Nat) | number (n : Nat) | binary (tag : Nat)
  deriving DecidableEq, Repr

def glyph (c : Char) : Option Glyph :=
  match c with
  | 'A' => some (.add 4) | 'B' => some (.add 5) | 'C' => some (.add 3)
  | 'X' => some (.clear 4) | 'Y' => some (.clear 5) | 'Z' => some (.clear 3)
  | 'a' => some (.param 4) | 'b' => some (.param 5) | 'c' => some (.param 3)
  | 'i' => some (.binary 0) | 'm' => some (.binary 1) | 'u' => some (.binary 2) | 'e' => some (.binary 3)
  | _ => if c.isDigit then some (.number (c.toNat-48)) else none

def pushAtoms : List Atom := [.loop 2 [6], .pair, .loop 7 [2]]
def combineAtoms : List Atom := [.split, .loop 7 [2], .pair, .loop 7 [1,1,1,1]]

def Glyph.atoms : Glyph → List Atom
  | .add r => [.add r] | .clear r => [.loop r []]
  | .number n => pushAtoms ++ List.replicate n (.add 1)
  | .binary tag => combineAtoms ++ List.replicate tag (.add 1)
  | .param r => pushAtoms ++ [.loop r [6,1], .loop 6 [r]]

def route (c : Char) : Nat → List Atom → Option Nat
  | pc, [] => some pc
  | pc, op :: rest => do route c (← resolve c pc op) rest

theorem route_sound {c pc dest ops} (ok : route c pc ops = some dest) (s : (Store Nat)) :
    Runs (code c) pc s dest (ops.foldl Atom.effect s) := by
  induction ops generalizing pc s with
  | nil =>
    have := Option.some.inj ok; subst dest; exact .refl _ _
  | cons op rest ih =>
    cases h : resolve c pc op with
    | none => simp [route,h] at ok
    | some y =>
      simp [route,h] at ok
      exact (resolve_sound h s).trans (ih ok _)

def start (c : Char) := (MacroProgram.compile c).map Prod.fst

def checks (c : Char) : Bool := ((do
  let pc ← start c
  let g ← glyph c
  route c pc g.atoms) : Option Nat) == some MacroProgram.exit

def alphabet : Array Char := #['0','1','2','3','4','5','6','7','8','9','a','b','c','A','B','C','X','Y','Z','i','m','u','e']

set_option maxHeartbeats 5000000 in
theorem letter_checks : ∀ i : Fin 23, checks alphabet[i.val]! = true := by decide +kernel

theorem starts_before_exit {c pc} (supported : c ∈ alphabet.toList) (hs : start c = some pc) :
    pc ≠ MacroProgram.exit := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp supported
  have spelling : alphabet[i]! = c := by simpa [getElem!_pos,show i < alphabet.size from hi] using e
  have small : ∀ i : Fin 23, (start alphabet[i.val]!).getD 63 < 63 := by decide +kernel
  have bound := small ⟨i,hi⟩
  rw [spelling,hs] at bound
  change pc < 63 at bound
  change pc ≠ 63
  omega

theorem letter_run {c pc g} (verified : checks c) (entry : start c = some pc)
    (h : glyph c = some g) (s : (Store Nat)) :
    Runs (code c) pc s MacroProgram.exit (g.atoms.foldl Atom.effect s) := by
  apply route_sound
  simpa [checks,entry,h] using verified

end I0_387.Source.CounterMacros
