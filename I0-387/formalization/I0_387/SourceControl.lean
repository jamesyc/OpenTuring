module
public import I0_387.TemplateCache
public import I0_387.SourceData

/-! A source interpreter for the predecessor program with the I0-387 EXTRA
replacement. An original site is a binary path preceded by a leading `1`.
Missing address bits read as zero. The new word uses disjoint local program
counters. Word exits enter the next operator, or resume the source dispatcher. -/
@[expose] public section
namespace I0_387.SourceControl
open OpenTuring.RegisterMachine.Observable SourceData

/-- Return the complete path and its terminal instruction. -/
def decode (path : Nat) : Option (Nat × Nat) :=
  let rec go (fuel : Nat) (q acc rem : Nat) : Option (Nat × Nat) := do
    if q < 1000 then return (acc,q)
    match fuel with
    | 0 => none
    | n+1 =>
      guard (q ≤ 1367)
      let bit := rem != 0 && path.testBit (rem-1)
      go n (child q bit) (2*acc+bit.toNat) (rem-1)
  if path == 0 then none else go 46 1367 1 path.log2

/-- Drop the suffix through the kth occurrence of the given bit. -/
def cut (s bit count : Nat) : Nat :=
  let rec go : Nat → Nat → Nat → Nat
    | 0, _, _ => 1
    | n+1, v, k => if k == 0 then v else if v ≤ 1 then 1 else
        go n (v/2) (if v%2 == bit then k-1 else k)
  go 47 s count

def advance (s : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, _ => 1
    | n+1, v => if v ≤ 1 then 1 else if v%2 == 0 then v+1 else go n (v/2)
  go 47 s

def increments : List Nat := [36,55,90,85,72,73,86,69,121]
def decrements : List Nat := [32,23,75,67,89,71,54,39,56]

def indexOf (key : Nat) : List Nat → Option Nat
  | [] => none
  | i :: more => if i == key then some 0 else (indexOf key more).map Nat.succ

def base : Nat := 2^50


/-- Build the small operator templates once, indexed by ASCII character. -/
def templates := MacroProgram.cachedTemplates

theorem templates_exact : templates = (Array.range 128).map (fun n => MacroProgram.compile (Char.ofNat n)) :=
  MacroProgram.cachedTemplates_exact

def template (i : Nat) : Option (Nat × MacroProgram.Code) := do
  guard (i < 511)
  (← templates[(newChar i).toNat]?)

def entry (i : Nat) : Option Nat := do
  if i == 511 then return 16
  let (h,_) ← template i
  return base + 64*i+h

/-- Entry and return sites delimit the source macros. -/
def extraEntry : Nat := 706912

def original (pc : Nat) : Option (Nat ⊕ Instr Nat Nat) := do
  let (s,q) ← decode pc
  if s == extraEntry then return .inl (← entry 0)
  if 7 ≤ q && q ≤ 9 then return .inl (cut s 1 (10-q))
  if q == 24 then return .inl (advance (cut s 0 1))
  if q == 33 then return .inl (advance s)
  if q == 344 then return .inr .halt
  for k in [0, 1, 2] do
    if let some slot := indexOf (q-400*k) increments then
      return .inr (.inc slot (if k == 0 then advance s else cut s 1 k))
  if let some slot := indexOf q decrements then
    return .inr (.dec slot (advance (cut s 0 1)) (advance s))
  if let some slot := indexOf (q-600) decrements then
    return .inr (.dec slot (advance s) s)
  none

def wordStep (pc : Nat) : Option (Instr Nat Nat) := do
  let i := (pc-base)/64
  let (_,code) ← template i
  let norm := fun j => if j == MacroProgram.exit then entry (i+1) else some (base+64*i+j)
  match ← code[(pc-base)%64]? with
  | .inc r j => return .inc r (← norm j)
  | .dec r z p => return .dec r (← norm z) (← norm p)
  | .halt => none

def observe : Nat → Nat → Option (Instr Nat Nat)
  | 0, _ => none
  | n+1, pc => do
    if pc ≥ base then wordStep pc else
    match ← original pc with
    | .inl next => observe n next
    | .inr op => return op

def sourceStep : Program Nat Nat := observe 12

def sourceStart : Nat := 1

end I0_387.SourceControl
