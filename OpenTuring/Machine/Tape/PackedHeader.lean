module
public import OpenTuring.Machine.Tape.SymbolicTrace
@[expose] public section

namespace OpenTuring.Machine.Tape.PackedHeader

open OpenTuring.Machine.Packed

variable {format : RowFormat}

/-- Prepend a known bit to a word whose high bit is a sentinel. -/
def push (b : Bool) (s : Nat) := 2*s+b.toNat

/-- Read known cells toward the sentinel, starting with the low bit. -/
def bits (s : Nat) : List Atom :=
  if s < 2 then [] else .bit (s%2 == 1) :: bits (s/2)
termination_by s
decreasing_by omega

private theorem bits_push {s : Nat} (h : s ≠ 0) (b : Bool) :
    bits (push b s) = .bit b :: bits s := by
  rw [bits]
  have ge : ¬ push b s < 2 := by cases b <;> simp [push] <;> omega
  rw [ite_eq_right ge]
  congr 1
  · cases b <;> simp [push, Nat.add_mod]
  · congr 1; cases b <;> simp [push] <;> omega

def packBits : List Bool → Nat
  | [] => 1
  | b::bs => push b (packBits bs)

theorem pack_pos (bs) : packBits bs ≠ 0 := by
  induction bs with
  | nil => decide
  | cons b _ ih => simp only [packBits,push]; omega

theorem bits_pack (bs) : bits (packBits bs) = bs.map OpenTuring.Machine.Tape.Atom.bit := by
  induction bs with
  | nil => rw [packBits,bits]; decide
  | cons b _ ih => rw [packBits,bits_push (pack_pos _),ih]; rfl

structure State where
  q : Nat
  dir : Bool
  rear : Nat
  front : Nat
  deriving BEq,DecidableEq,Repr

def State.window (s : State) : WordConfig := ⟨s.q,s.dir,bits s.rear,bits s.front⟩

/-- A literal step reads neither of the two opaque tails. -/
def advance (machine : Machine format) (s : State) : Option State :=
  if s.front < 2 || s.rear == 0 || s.q ≥ machine.workingStates then none else
    let row := machine.table.lookup (2 * s.q + s.front % 2)
    let d := row%2 == 1
    let w := row/2%2 == 1
    if d == s.dir then some ⟨row/4,d,push w s.rear,s.front/2⟩
    else some ⟨row/4,d,push w (s.front/2),s.rear⟩

theorem advance_sound {machine : Machine format} {straightRows carryStates} {s t}
    (e : advance machine s = some t) :
    symStep machine straightRows carryStates s.window = some t.window := by
  rcases s with ⟨q,dir,rear,front⟩
  simp only [advance] at e
  split at e
  · contradiction
  rename_i safe
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,not_or] at safe
  obtain ⟨⟨known,back⟩,valid⟩ := safe
  have tail : front/2 ≠ 0 := by omega
  have eql : front%2 = (front%2 == 1).toNat := by
    rcases Nat.mod_two_eq_zero_or_one front with h|h <;> simp [h]
  change symStep machine straightRows carryStates ⟨q,dir,bits rear,bits front⟩ = _
  rw [bits.eq_def front, ite_eq_right known]
  simp only [symStep, show q < machine.workingStates from by omega, ↓reduceIte]
  simp only [moveBit]
  rw [← eql]
  clear eql
  split at e <;> simp only [Option.some.injEq] at e <;> subst t <;> simp_all [State.window,bits_push]

/-- Place a run of identical known bits below a sentinel-terminated word. -/
def repeatBits (b : Bool) (n x : Nat) : Nat := 2^n*x + (2^n-1)*b.toNat

private theorem repeat_succ (b : Bool) (n x : Nat) :
    repeatBits b (n+1) x = push b (repeatBits b n x) := by
  have pos := Nat.two_pow_pos n
  have eq : 2 ^ (n+1) * x = 2 * (2 ^ n*x) := by rw [Nat.pow_succ, Nat.mul_comm (2^n) 2,Nat.mul_assoc]
  simp only [repeatBits,eq,push]
  cases b <;> simp [Nat.pow_succ] <;> omega

private theorem repeat_push (b : Bool) (n x : Nat) :
    repeatBits b n (push b x) = push b (repeatBits b n x) := by
  induction n with
  | zero => simp [repeatBits]
  | succ n ih => rw [repeat_succ,ih,repeat_succ]

private theorem push_read (b : Bool) (x : Nat) : push b x % 2 = b.toNat := by
  cases b <;> simp [push,Nat.add_mod]

private theorem push_tail (b : Bool) (x : Nat) : push b x / 2 = x := by
  cases b <;> simp [push] <;> omega

private theorem single {machine : Machine format} {q : Nat} {d b w : Bool} (valid : q < machine.workingStates)
    (row : machine.table.lookup (2 * q + b.toNat) = 4*q + 2*w.toNat + d.toNat) (x y : Nat)
    (known : x ≠ 0) (back : y ≠ 0) :
    advance machine ⟨q,d,y,push b x⟩ = some ⟨q,d,push w y,x⟩ := by
  have width : ¬ push b x < 2 := by cases b <;> simp [push] <;> omega
  have safe : ¬ q ≥ machine.workingStates := by omega
  have dir : ((4*q + 2*w.toNat + d.toNat) % 2 == 1) = d := by
    cases w <;> cases d <;> simp <;> omega
  have write : ((4*q + 2*w.toNat + d.toNat)/2%2 == 1) = w := by
    cases w <;> cases d <;> simp <;> omega
  have next : (4*q + 2*w.toNat + d.toNat)/4 = q := by cases w <;> cases d <;> simp <;> omega
  simp [advance,width,back,safe,push_read,row,push_tail,dir,write,next]

private theorem slide {machine : Machine format} {straightRows carryStates} {q : Nat} {d b w : Bool} (valid : q < machine.workingStates)
    (row : machine.table.lookup (2 * q + b.toNat) = 4*q + 2*w.toNat + d.toNat)
    (n x y : Nat) (known : x ≠ 0) (back : y ≠ 0) (l r : List Atom) :
    Trace (symStep machine straightRows carryStates) (extend (State.mk q d y (repeatBits b n x)).window l r)
      (extend (State.mk q d (repeatBits w n y) x).window l r) := by
  induction n generalizing y with
  | zero => simp [repeatBits]; exact .refl _
  | succ n ih =>
    have pos : repeatBits b n x ≠ 0 := by
      have : 0 < 2^n*x := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
      unfold repeatBits
      omega
    have by' : push w y ≠ 0 := by cases w <;> simp [push] <;> omega
    rw [repeat_succ,repeat_succ]
    exact .trans (.step (symStep_extend (advance_sound (single valid row _ _ pos back)) l r))
      (by simpa only [repeat_push] using ih (push w y) by')

/-- Skip eight identical binary cells if the literal transition keeps both
its direction and its state. The front sentinel must lie outside the run. -/
def skip (machine : Machine format) (s : State) : Option State :=
  let byte := s.front % 256
  let b := byte == 255
  if s.front < 256 || (byte != 0 && !b) || s.rear == 0 || s.q ≥ machine.workingStates then none else
    let row := machine.table.lookup (2 * s.q + b.toNat)
    let w := row / 2 % 2 == 1
    if row == 4*s.q + 2*w.toNat + s.dir.toNat then
      some ⟨s.q,s.dir,repeatBits w 8 s.rear,s.front/256⟩
    else none

private theorem skip_trace {machine : Machine format} {straightRows carryStates} {s t : State} (ok : skip machine s = some t) (l r) :
    Trace (symStep machine straightRows carryStates) (extend s.window l r) (extend t.window l r) := by
  rcases s with ⟨q,d,y,f⟩
  simp only [skip] at ok
  split at ok <;> try contradiction
  rename_i safe
  split at ok <;> try contradiction
  rename_i row
  obtain rfl := Option.some.inj ok
  simp only [Bool.or_eq_true, Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.not_eq_true',
    not_or] at safe
  have bound : 256 ≤ f := by omega
  have x : f/256 ≠ 0 := by omega
  have byte : f = repeatBits (f % 256 == 255) 8 (f/256) := by
    by_cases h : f % 256 = 255
    · simp [repeatBits,h]; omega
    · have z : f % 256 = 0 := by simpa [h] using safe.1.1.2
      simp [repeatBits,z]; omega
  have proof := slide (straightRows := straightRows) (carryStates := carryStates) (b := f % 256 == 255) (by omega : q < machine.workingStates)
    (beq_iff_eq.mp row) 8 (f/256) y x (by omega) l r
  simpa only [← byte] using proof

/-- Check all intermediate literal states. The initial state is checked by the
caller; the final state of an eight-cell skip is checked by the next scan iteration. -/
def clearPrefix (machine : Machine format) (stop : State → Bool) : Nat → State → Bool
  | 0, _ => true
  | n + 1, s => match advance machine s with
    | none => false
    | some next => !stop next && clearPrefix machine stop n next

theorem clearPrefix_avoids {machine : Machine format} {stop n s k t}
    (clear : clearPrefix machine stop n s = true) (positive : 0 < k) (bound : k ≤ n)
    (ran : OpenTuring.PartialRun.advance (advance machine) s k = some t) : stop t = false := by
  induction n generalizing s k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases first : advance machine s with
      | none => simp [clearPrefix, first] at clear
      | some next =>
        have checked : stop next = false ∧ clearPrefix machine stop n next = true := by
          simpa [clearPrefix, first] using clear
        have rest : OpenTuring.PartialRun.advance (advance machine) next k = some t := by
          simpa only [OpenTuring.PartialRun.advance_succ_left, first, Option.bind_some] using ran
        cases k with
        | zero =>
          have same : next = t := Option.some.inj rest
          exact same ▸ checked.1
        | succ k => exact ih checked.2 (by omega) (by omega) rest

/-- A skip is usable only when its seven intermediate states do not satisfy `stop`.
This checked contract permits arbitrary predicates, including tape-dependent ones. -/
def skipIfSafe (machine : Machine format) (stop : State → Bool) (s : State) : Option State :=
  match skip machine s with
  | none => none
  | some target => if clearPrefix machine stop 7 s then some target else none

theorem skipIfSafe_spec {machine : Machine format} {stop s t}
    (ok : skipIfSafe machine stop s = some t) :
    skip machine s = some t ∧ clearPrefix machine stop 7 s = true := by
  unfold skipIfSafe at ok
  cases h : skip machine s with
  | none => simp [h] at ok
  | some target =>
    simp only [h] at ok
    split at ok
    · cases ok; exact ⟨rfl, by assumption⟩
    · cases ok

theorem skipIfSafe_avoids {machine : Machine format} {stop s target k state}
    (skipped : skipIfSafe machine stop s = some target) (positive : 0 < k) (before : k < 8)
    (ran : OpenTuring.PartialRun.advance (advance machine) s k = some state) : stop state = false :=
  clearPrefix_avoids (skipIfSafe_spec skipped).2 positive (by omega) ran

/-- Search outcomes preserve the current state for diagnostics or resumption. -/
inductive ScanResult where
  | found (state : State)
  | exhausted (state : State)
  | blocked (state : State)
  deriving DecidableEq, Repr

def ScanResult.found? : ScanResult → Option State
  | .found state => some state
  | _ => none

/-- Fuel counts inspected scan positions. A safe eight-cell skip costs one unit;
when a stop lies inside the skip, literal steps expose that state instead. -/
def scan (machine : Machine format) (stop : State → Bool) : Nat → State → ScanResult
  | 0, s => .exhausted s
  | n+1, s =>
    if stop s then .found s else
      match skipIfSafe machine stop s with
      | some t => scan machine stop n t
      | none => match advance machine s with
        | none => .blocked s
        | some t => scan machine stop n t

theorem scan_stopped {machine : Machine format} {stop fuel s t}
    (ok : (scan machine stop fuel s).found? = some t) : stop t = true := by
  induction fuel generalizing s with
  | zero => simp [scan, ScanResult.found?] at ok
  | succ fuel ih =>
    by_cases done : stop s = true
    · simp [scan, done, ScanResult.found?] at ok
      exact ok ▸ done
    · cases skipped : skipIfSafe machine stop s with
      | some next => exact ih (by simpa [scan, done, skipped] using ok)
      | none =>
        cases step : advance machine s with
        | none => simp [scan, done, skipped, step, ScanResult.found?] at ok
        | some next => exact ih (by simpa [scan, done, skipped, step] using ok)

theorem scan_trace {machine : Machine format} {straightRows carryStates} {stop fuel s t} (ok : (scan machine stop fuel s).found? = some t) (l r) :
    Trace (symStep machine straightRows carryStates) (extend s.window l r) (extend t.window l r) := by
  induction fuel generalizing s with
  | zero => simp [scan, ScanResult.found?] at ok
  | succ n ih =>
    by_cases done : stop s
    · simp [scan,ScanResult.found?,done] at ok; subst_vars; exact .refl _
    cases next : skipIfSafe machine stop s with
    | some u => exact .trans (skip_trace (skipIfSafe_spec next).1 l r) (ih (by simpa [scan,ScanResult.found?,done,next] using ok))
    | none =>
      cases first : advance machine s with
      | none => simp [scan,ScanResult.found?,done,next,first] at ok
      | some u =>
        exact .trans (.step (symStep_extend (advance_sound first) l r))
          (ih (by simpa [scan,ScanResult.found?,done,next,first] using ok))

/-- If the initial window is not a stop, take one literal step before using
the scanner. This supplies the first step of a nonempty trace. -/
def fastSeek (machine : Machine format) (stop : State → Bool) (fuel : Nat) (s : State) : Option State :=
  if stop s then some s else (advance machine s).bind (fun state => (scan machine stop fuel state).found?)

theorem fastSeek_first {machine : Machine format} {straightRows carryStates} {stop fuel s t} (start : stop s = false)
    (h : fastSeek machine stop fuel s = some t) (l r) :
    FirstTrace (symStep machine straightRows carryStates) (extend s.window l r) (extend t.window l r) := by
  cases e : advance machine s with
  | none => simp [fastSeek,start,e] at h
  | some u => exact ⟨_,symStep_extend (advance_sound e) l r,
      scan_trace (by simpa [fastSeek,start,e] using h) l r⟩

theorem fastSeek_trace {machine : Machine format} {straightRows carryStates} {stop fuel s t} (h : fastSeek machine stop fuel s = some t) (l r) :
    Trace (symStep machine straightRows carryStates) (extend s.window l r) (extend t.window l r) := by
  cases done : stop s with
  | false =>
    obtain ⟨u,step,tail⟩ := fastSeek_first (straightRows := straightRows) (carryStates := carryStates) done h l r
    exact FirstTrace.trace ⟨u,step,tail⟩
  | true => simp [fastSeek,done] at h; subst_vars; exact .refl _

end OpenTuring.Machine.Tape.PackedHeader
