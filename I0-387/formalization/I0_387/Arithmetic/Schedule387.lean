module
public import I0_387.Arithmetic.Reader387
public import OpenTuring.Calculus.CommandPackets
public import OpenTuring.Search.PendingInput


/-! Exact candidate seeding, two additive input readers, and dispatch for
the literal 387 source controller. All counters range over the PA model. -/
@[expose] public section
namespace I0_387Native.Program
open OpenTuring.RegisterMachine.Observable (Program)
open I0_387Native.Physical OpenTuring.Internal OpenTuring.Arithmetic.Machine.Offset
open I0_387.SourceControl (sourceStep)
open OpenTuring.Calculus.ProofCommands (ProofStore)
open OpenTuring.Search.ModelScheduler (pendingInput nextIndex)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
attribute [local irreducible] Seen At AtPhysical sourceStep

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def fresh : Nat := 16

noncomputable def seeded (s : Store V) : Store V :=
  if s 8 = 0 then OpenTuring.Store.set (OpenTuring.Store.set s 0 (s 0+1)) 8 (s 0)
  else OpenTuring.Store.set s 8 (s 8-1)

set_option maxRecDepth 10000 in
theorem Seen.seed {nodes start s}
    (here : Seen sourceStep nodes start fresh (s : Store V))
    (closed : StepClosed sourceStep I0_387.physicalStep (fun n => n ∈ nodes))
    (scratch : s 7 = 0) : Seen sourceStep nodes start (Reader.selector.site 0) (seeded s) := by
  have test : sourceStep fresh = some (.dec 8 9 17) := by decide +kernel
  by_cases empty : s 8 = 0
  · have first : Seen sourceStep nodes start 36 s :=
      Seen.congr (by decide +kernel : sourceStep 9 = sourceStep 36)
        (here.decrement_zero closed test empty)
    let copied := OpenTuring.Store.set (OpenTuring.Store.set (OpenTuring.Store.set s 0 0) 8 (s 8+s 0)) 7 (s 7+s 0)
    have copyAt : Seen sourceStep nodes start 76 copied := first.copy closed
      (by decide +kernel : Observes (duplicateCode 0 8 7) sourceStep (sites [36,74,75,76]) 4)
      (by decide) (by decide) (by decide)
    let increased := OpenTuring.Store.set copied 0 (copied 0+1)
    have bumpAt : Seen sourceStep nodes start 77 increased :=
      copyAt.increment closed (by decide +kernel : sourceStep 76 = some (.inc 0 77))
    have moved := bumpAt.move closed
      (by decide +kernel : Observes (transferCode 7 0) sourceStep (sites [77,76,160]) 3) (by decide)
    have same : OpenTuring.Store.set (OpenTuring.Store.set increased 7 0) 0 (increased 0+increased 7) = seeded s := by
      funext i
      by_cases h0 : i = 0 <;> by_cases h8 : i = 8 <;> by_cases h7 : i = 7 <;>
        simp_all [seeded,increased,copied,OpenTuring.Store.set,add_comm (1 : V)]
    exact same ▸ moved
  · obtain ⟨v,positive⟩ := eq_succ_of_pos (pos_iff_ne_zero.mpr empty)
    have moved := here.decrement_positive closed test positive
    have out := Seen.congr (by decide +kernel : sourceStep 17 = sourceStep (Reader.selector.site 0)) moved
    rw [seeded,ite_eq_right empty]
    simpa only [positive,add_tsub_cancel_right] using out

inductive Switch (p : Program Nat Nat) (r : Nat) : Nat → List Nat → Nat → Prop
  | done (a) : Switch p r a [] a
  | branch {a b c rest finish} (row : p a = some (.dec r c b))
      (next : Switch p r b rest finish) : Switch p r a (c::rest) finish

noncomputable def selectSite (fallback : Nat) : List Nat → V → Nat
  | [], _ => fallback
  | a::rest, n => if n = 0 then a else selectSite fallback rest (n-1)

theorem At.switch {p nodes start a finish exits r s}
    (here : At nodes start a (s : Store V))
    (closed : StepClosed p I0_387.physicalStep (fun n => n ∈ nodes))
    (rows : Switch p r a exits finish) :
    At nodes start (selectSite finish exits (s r)) (OpenTuring.Store.set s r (s r-(exits.length : V))) := by
  induction rows generalizing s with
  | done => simpa only [selectSite,List.length_nil,Nat.cast_zero,Arithmetic.sub_zero,write_read] using here
  | @branch a b c rest finish row more ih =>
    by_cases zero : s r = 0
    · have moved := here.decrement_zero closed row zero
      have debit : s r-((c::rest).length : V) = s r := by rw [zero]; simp
      rw [debit,write_read]
      simpa only [selectSite,zero,ite_true] using moved
    · obtain ⟨n,positive⟩ := eq_succ_of_pos (pos_iff_ne_zero.mpr zero)
      have moved := ih (here.decrement_positive closed row positive)
      have count : (n+1)-((rest.length+1 : Nat) : V) = n-(rest.length : V) := by
        rw [Nat.cast_succ,add_comm (rest.length : V),←Arithmetic.sub_sub,Arithmetic.add_sub_self]
      simpa [selectSite,zero,positive,write_at,write_overwrite,count,List.length_cons] using moved

inductive Handler where | mp | drop | nip | extra | ax
  deriving DecidableEq

def Handler.site : Handler → Nat
  | .mp => 352 | .drop => 1384 | .nip => 11048 | .extra => 88360 | .ax => 11309568

def dispatchSites : Nat → Nat := sites [42,344,2760,22088,11309568,352,1384,11048,88360]
def dispatchCode : Program Nat Nat
  | 0 => some (.dec 3 5 1)
  | 1 => some (.dec 3 6 2)
  | 2 => some (.dec 3 7 3)
  | 3 => some (.dec 3 8 4)
  | _ => none

def alternatives : List Nat := [Handler.mp.site,Handler.drop.site,Handler.nip.site,Handler.extra.site]

private theorem select_map (f : Nat → Nat) (fallback : Nat) (exits : List Nat) (n : V) :
    f (selectSite fallback exits n) = selectSite (f fallback) (exits.map f) n := by
  induction exits generalizing n with
  | nil => rfl
  | cons a rest ih => simp only [selectSite,List.map_cons]; split <;> simp only [ih]

set_option maxRecDepth 10000 in
theorem Seen.dispatch {nodes start s}
    (here : Seen sourceStep nodes start (Reader.operand.site 9) (s : Store V))
    (closed : StepClosed sourceStep I0_387.physicalStep (fun n => n ∈ nodes)) :
    Seen sourceStep nodes start (selectSite Handler.ax.site alternatives (s 3)) (OpenTuring.Store.set s 3 (s 3-4)) := by
  have localHere : At (observationNodes sourceStep dispatchSites 9 nodes) start 0 s :=
    at_observation.mpr ⟨by decide,here⟩
  have link : Observes dispatchCode sourceStep dispatchSites 9 := by decide +kernel
  have rows : Switch dispatchCode 3 0 [5,6,7,8] 4 :=
    .branch rfl (.branch rfl (.branch rfl (.branch rfl (.done 4))))
  have ran := localHere.switch (observation_closed link closed) rows
  have result := (at_observation.mp ran).2
  simpa only [select_map,show [5,6,7,8].map dispatchSites = alternatives from rfl,
    show dispatchSites 4 = Handler.ax.site from rfl,show [5,6,7,8].length = 4 from rfl,Nat.cast_ofNat]
    using result

def commandRegisters (next queue : V) (s : ProofStore V) : Store V
  | 0 => next | 1 => s.top | 2 => s.stack | 4 => s.operand | 5 => s.cache | 8 => queue | _ => 0

def AtCommand (nodes : List (Nat × Nat)) (next queue : V) (s : ProofStore V) : Prop :=
  Seen sourceStep nodes (0 : V) fresh (commandRegisters next queue s)


private theorem seed_fields (n q : V) (s : ProofStore V) :
    seeded (commandRegisters n q s) = commandRegisters (nextIndex n q) (pendingInput n q) s := by
  funext i
  by_cases empty : q = 0 <;> rcases i with _|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|i⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [seeded,commandRegisters,nextIndex,pendingInput,OpenTuring.Store.set,empty]

theorem AtCommand.decode {nodes n q s} (here : AtCommand nodes n q (s : ProofStore V))
    (closed : StepClosed sourceStep I0_387.physicalStep (fun x => x ∈ nodes)) :
    let packet := pendingInput n q
    let selector := cantorLeft packet
    let rest := cantorRight packet
    Seen sourceStep nodes (0 : V) (selectSite Handler.ax.site alternatives selector)
      (OpenTuring.Store.set (commandRegisters (nextIndex n q) (cantorRight rest)
        {s with operand := s.operand+cantorLeft rest}) 3 (selector-4)) := by
  have seed := here.seed closed rfl
  rw [seed_fields] at seed
  have first := seed.read .selector closed rfl rfl
  have first6 : readFields Reader.selector.source Reader.selector.destination
      (commandRegisters (nextIndex n q) (pendingInput n q) s) 6 = 0 := by rfl
  have first7 : readFields Reader.selector.source Reader.selector.destination
      (commandRegisters (nextIndex n q) (pendingInput n q) s) 7 = 0 := by rfl
  have second := first.read .operand closed first6 first7
  have fields : readFields Reader.operand.source Reader.operand.destination
      (readFields Reader.selector.source Reader.selector.destination
        (commandRegisters (nextIndex n q) (pendingInput n q) s)) =
      OpenTuring.Store.set (commandRegisters (nextIndex n q) (cantorRight (cantorRight (pendingInput n q)))
        {s with operand := s.operand+cantorLeft (cantorRight (pendingInput n q))}) 3
        (cantorLeft (pendingInput n q)) := by
    funext i
    rcases i with _|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|⟨_|i⟩⟩⟩⟩⟩⟩⟩⟩ <;>
      simp [readFields,Reader.source,Reader.destination,commandRegisters,OpenTuring.Store.set]
  rw [fields] at second
  have selected := second.dispatch closed
  simpa only [write_at,write_overwrite] using selected

end I0_387Native.Program
