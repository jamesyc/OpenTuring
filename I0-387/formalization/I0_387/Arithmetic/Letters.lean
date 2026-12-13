module
public import I0_387.Arithmetic.Split
public import I0_387.Source.LetterRun


/-! The already checked letter layouts are interpreted over arbitrary
arithmetic-model register values. All counter loops use internal induction;
the letter alphabet and its finite instruction layouts are shared. -/
@[expose] public section
namespace I0_387Native.Program
open OpenTuring.RegisterMachine.Observable (Program Closed)
open I0_387Native.Physical OpenTuring.Internal OpenTuring.Arithmetic.Machine.Offset
open I0_387.Source.CounterMacros (Atom Glyph incrementsTo loopEnd code pairRows splitRows resolve route start checks glyph)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
attribute [local irreducible] At AtPhysical fullFrame I0_387.offsetMachine trace

noncomputable def addList (s : Store V) (js : List Nat) : Store V := fun i => s i + (js.count i : V)
noncomputable def consume (s : Store V) (r : Nat) (js : List Nat) : Store V :=
  fun i => if i = r then 0 else s i + (js.count i : V) * s r

private theorem add_cons (s : Store V) (j : Nat) (js : List Nat) :
    addList (OpenTuring.Store.set s j (s j+1)) js = addList s (j::js) := by
  funext i
  by_cases h : i = j
  · subst i; simp [addList,OpenTuring.Store.set,add_assoc,add_comm (1 : V)]
  · have hh : j ≠ i := Ne.symm h
    simp [addList,OpenTuring.Store.set,h,hh]

theorem At.runIncrements {nodes : List (Nat × Nat)} {p : Program Nat Nat}
    (closed : StepClosed p I0_387.physicalStep (fun n => n ∈ nodes))
    {begin : V} {pc dest js s} (here : At nodes begin pc s) (ok : incrementsTo p js pc = some dest) :
    At nodes begin dest (addList s js) := by
  induction js generalizing pc s with
  | nil =>
    have eq : pc = dest := Option.some.inj ok
    subst dest
    have empty : addList s [] = s := by funext i; simp [addList]
    rwa [empty]
  | cons j js ih =>
    cases row : p pc with
    | none => simp [incrementsTo,row] at ok
    | some op =>
      cases op with
      | inc r next =>
        by_cases eq : r = j <;> simp [incrementsTo,row,eq] at ok
        subst j
        rw [←add_cons]
        exact ih (here.increment closed row) ok
      | _ => simp [incrementsTo,row] at ok

theorem At.runLoop {nodes : List (Nat × Nat)} {p : Program Nat Nat}
    (closed : StepClosed p I0_387.physicalStep (fun n => n ∈ nodes))
    {begin : V} {pc dest r js s} (here : At nodes begin pc s) (ok : loopEnd p r js pc = some dest) :
    At nodes begin dest (consume s r js) := by
  cases row : p pc with
  | none => simp [loopEnd,row] at ok
  | some op =>
    cases op with
    | dec k no yes =>
      simp [loopEnd,row] at ok
      obtain ⟨⟨⟨rfl,disjoint⟩,back⟩,rfl⟩ := ok
      let delta (i : Nat) : V := js.count i
      have noDebit : delta k = 0 := by simp [delta,List.count_eq_zero_of_not_mem disjoint]
      have cycle (t : Store V) (ready : At nodes begin yes t) : At nodes begin pc (scaled t delta 1) := by
        have same : addList t js = scaled t delta 1 := by funext i; simp [addList,scaled,delta]
        exact same ▸ ready.runIncrements closed back
      have moved := here.accumulate closed row noDebit cycle
      have output : OpenTuring.Store.set (scaled s delta (s k)) k 0 = consume s k js := by
        funext i
        by_cases h : i = k <;> simp [OpenTuring.Store.set,scaled,delta,consume,h,mul_comm]
      exact output ▸ moved
    | _ => simp [loopEnd,row] at ok

noncomputable def effect (s : Store V) : Atom → Store V
  | .add r => OpenTuring.Store.set s r (s r+1)
  | .loop r credits => consume s r credits
  | .pair => paired 1 6 7 s
  | .split => unpaired 6 7 (OpenTuring.Store.set s 2 0) (cantor (s 6) (s 7)+s 2)

theorem At.runAtom {nodes : List (Nat × Nat)} {c : Char}
    (closed : StepClosed (code c) I0_387.physicalStep (fun n => n ∈ nodes))
    {begin : V} {pc op dest s} (here : At nodes begin pc s) (ok : resolve c pc op = some dest) :
    At nodes begin dest (effect s op) := by
  cases op with
  | add r =>
    have moved := here.runIncrements closed ok
    have same : addList s [r] = OpenTuring.Store.set s r (s r+1) := by
      funext i
      by_cases h : i = r
      · subst i; simp [addList,OpenTuring.Store.set]
      · have hh := Ne.symm h; simp [addList,OpenTuring.Store.set,h,hh]
    simpa only [effect,same] using moved
  | loop r js => exact here.runLoop closed ok
  | pair =>
    cases row : code c (pc+4) with
    | none => simp [resolve,row] at ok
    | some instr =>
      cases instr with
      | dec j e p =>
        by_cases h : pairRows c pc e <;> simp [resolve,row,h] at ok
        subst dest
        obtain ⟨r₀,r₁,r₂,r₃,r₄,r₅,r₆⟩ := h
        let rows : PairRows (code c) pc e 1 6 7 :=
          ⟨pc+6,pc+5,pc+4,pc+2,pc+3,pc+1,r₀,r₁,r₂,r₃,r₄,r₅,r₆⟩
        exact here.pair closed rows (by decide) (by decide) (by decide)
      | _ => simp [resolve,row] at ok
  | split =>
    by_cases h : splitRows c pc <;> simp [resolve,h] at ok
    subst dest
    obtain ⟨r₀,r₁,r₂,r₃,r₄⟩ := h
    let rows : SplitRows (code c) pc (pc-2) 2 6 7 :=
      ⟨pc+4,pc+3,pc+1,pc+2,r₀,r₁,r₂,r₃,r₄⟩
    exact here.split closed rows (by decide) (by decide) (by decide)

theorem At.runRoute {nodes : List (Nat × Nat)} {c : Char}
    (closed : StepClosed (code c) I0_387.physicalStep (fun n => n ∈ nodes))
    {begin : V} {pc dest ops s} (here : At nodes begin pc s) (ok : route c pc ops = some dest) :
    At nodes begin dest (ops.foldl effect s) := by
  induction ops generalizing pc s with
  | nil =>
    have eq : pc = dest := Option.some.inj ok
    subst dest
    exact here
  | cons op rest ih =>
    cases step : resolve c pc op with
    | none => simp [route,step] at ok
    | some y =>
      simp [route,step] at ok
      exact ih (here.runAtom closed step) ok

theorem At.letter {nodes : List (Nat × Nat)} {c : Char}
    (closed : StepClosed (code c) I0_387.physicalStep (fun n => n ∈ nodes))
    {begin : V} {pc g s} (here : At nodes begin pc s)
    (verified : checks c) (entry : start c = some pc) (desc : glyph c = some g) :
    At nodes begin I0_387.MacroProgram.exit (g.atoms.foldl effect s) := by
  apply here.runRoute closed
  simpa [checks,entry,desc] using verified

end I0_387Native.Program
