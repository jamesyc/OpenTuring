module
public import I0_387.Physical
public import I0_387.SourceControl

/-! The source address determines the observable physical address. Inherited
labels use bit reversal. Replacement labels use a route inside the current
operator, starting at the physical entry of that operator. -/

@[expose] public section
namespace I0_387.Comparison
open OpenTuring.RegisterMachine.Observable

/-- Follow silent moves to the address of the next observable instruction. -/
def normalize : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel+1, a => do
    match ← Physical.dispatch a with
    | .observe _ => return a
    | .pure b => normalize fuel b

/-- A successful silent normalization preserves the next observable operation. -/
theorem normalize_sound {fuel a b : Nat} (h : normalize fuel a = some b)
    {extra : Nat} : Physical.observe (fuel + extra) a = Physical.observe (fuel + extra) b := by
  induction fuel generalizing a with
  | zero => contradiction
  | succ fuel ih =>
    cases hd : Physical.dispatch a with
    | none => simp [normalize,hd] at h
    | some d =>
      cases d with
      | observe op =>
        have : a = b := by simpa [normalize,hd] using h
        subst b
        rfl
      | pure next =>
        have hn : normalize fuel next = some b := by simpa [normalize,hd] using h
        have stable : ∃ op, Physical.dispatch b = some (.observe op) := by
          clear h hd ih a
          induction fuel generalizing next with
          | zero => contradiction
          | succ n prev =>
            cases hd : Physical.dispatch next with
            | none => simp [normalize,hd] at hn
            | some d =>
              cases d with
              | observe op =>
                have : next = b := by simpa [normalize,hd] using hn
                subst next
                exact ⟨op,hd⟩
              | pure more => exact prev more (by simpa [normalize,hd] using hn)
        have nonzero : 0 < fuel + extra := by
          cases fuel with
          | zero => contradiction
          | succ n => omega
        obtain ⟨op,obs⟩ := stable
        rw [show fuel + 1 + extra = (fuel + extra) + 1 by omega, Physical.observe, hd]
        change Physical.observe (fuel + extra) next = _
        rw [ih hn]
        cases hx : fuel + extra with
        | zero => omega
        | succ n => simp [Physical.observe,obs]

def agrees (a b : Nat) : Bool := a == b || normalize 7 a == some b

theorem agrees_sound {a b : Nat} (h : agrees a b = true) : physicalStep a = physicalStep b := by
  rcases Bool.or_eq_true_iff.mp h with same | norm
  · rw [beq_iff_eq.mp same]
  · exact normalize_sound (extra := 0) (beq_iff_eq.mp norm)

/-- Drop the leading marker and reverse the path into reader order. -/
def reversePath (a : Nat) : Nat :=
  a.log2.fold (fun i _ acc => 2 * acc + (a.testBit i).toNat) 0

def children : Instr Nat Nat → List (Bool × Nat)
  | .halt => []
  | .inc _ p => [(false,p)]
  | .dec _ z p => [(false,z),(true,p)]

abbrev Routes := Array (Option (List Bool))

/-- Breadth-first routes inside one operator. The continuation at local
address 63 is a leaf, and loops never add a second route to a site. -/
def routeSearch (code : MacroProgram.Code) :
    Nat → List (Nat × List Bool) → Routes → Routes
  | 0, _, seen => seen
  | _, [], seen => seen
  | fuel+1, (j, path) :: rest, seen =>
    if j ≥ seen.size || (seen[j]?.join).isSome then routeSearch code fuel rest seen
    else
      let more := ((code[j]?).map children).getD []
      let next := more.map fun (b,k) => (k,b::path)
      routeSearch code fuel (rest ++ next) (seen.set! j (some path))

def routes (i : Nat) : Option Routes := do
  let (first, code) ← SourceControl.template i
  return routeSearch code 129 [(first,[])] (Array.replicate 64 none)

def follow (a : Nat) : List Bool → Option Nat
  | [] => normalize 7 a
  | b :: bs => do
    let next ← match ← physicalStep a with
      | .inc _ p => if b then none else some p
      | .dec _ z p => some (if b then p else z)
      | .halt => none
    follow next bs

def target (a : Nat) (rs : Routes) (j : Nat) : Option Nat := do
  let path ← rs[j]?.join
  follow a path.reverse

/-- The next operator starts at the continuation of this operator's route. -/
def entries : Option (Array Nat) := do
  let first ← normalize 7 (reversePath SourceControl.extraEntry)
  (List.range 511).foldlM (fun es i => do
    let a ← es.back?
    let next ← target a (← routes i) MacroProgram.exit
    return es.push next) #[first]

def mappedWith (rs : Nat → Option Routes) (es : Array Nat) (pc : Nat) : Option Nat := do
  if pc < SourceControl.base then normalize 7 (reversePath pc) else
    let offset := pc - SourceControl.base
    let i := offset / 64
    target (← es[i]?) (← rs i) (offset % 64)

def mapped := mappedWith routes

end I0_387.Comparison
