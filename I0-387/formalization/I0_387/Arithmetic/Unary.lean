module
public import I0_387.Arithmetic.Tape
public import I0_387.UnaryRegister

/-! The literal reflected unary-register operations over arbitrary elements
of an arithmetic model. Only the number of register blocks is externally finite.
Their contents and the scan/copy clocks can be internally nonstandard. -/
@[expose] public section
namespace I0_387Native.Unary
open OpenTuring.Machine.Offset OpenTuring.Arithmetic.Machine.Offset
open I0_387.Unary (Goes Selector incChain decChain inc_rows dec_rows)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
noncomputable abbrev z := modelPush (V := V) false
noncomputable abbrev o := modelPush (V := V) true
noncomputable abbrev ones := modelRepeat (V := V) true
noncomputable def away (q : Nat) (file program : V) := modelConfig q program file
noncomputable def back (q : Nat) (file program : V) := modelFromLeft q program file
abbrev Runs (a b : V) := ModelReaches I0_387.offsetMachine a b

theorem back_push (q : Nat) (b : Bool) (a p : V) :
    back q a (modelPush b p) = away q (modelPush b a) p := modelFromLeft_push q b p a

private theorem transition_of_goes {q t : Nat} {b w d : Bool} (h : Goes q b w d t) :
    row I0_387.offsetMachine q b = transitionCode w d t := by
  unfold Goes at h
  rw [h]
  unfold push transitionCode
  omega

theorem outward {q t : Nat} {b w : Bool} (h : Goes q b w true t) (a p : V) :
    Runs (away q (modelPush b a) p) (away t a (modelPush w p)) :=
  .right (transition_of_goes h) p a

theorem inward {q t : Nat} {b w : Bool} (h : Goes q b w false t) (a p : V) :
    Runs (back q a (modelPush b p)) (back t (modelPush w a) p) :=
  .moveLeft (transition_of_goes h) p a

@[simp] theorem ones_zero (t : V) : ones 0 t = t := modelRepeat_zero true t
@[simp] theorem ones_succ (n t : V) : ones (n+1) t = o (ones n t) := modelRepeat_succ true n t
@[simp] theorem ones_one (t : V) : ones 1 t = o t := by
  simpa only [zero_add,ones_zero] using ones_succ (0 : V) t

theorem ones_slide (n t : V) : ones n (o t) = ones (n+1) t := by
  change modelRepeat true n (modelPush true t) = modelRepeat true (n+1) t
  rw [modelRepeat_push,modelRepeat_succ]

theorem scan_away {q : Nat} (h : Goes q true true true q) (n a p : V) :
    Runs (away q (ones n a) p) (away q a (ones n p)) :=
  .scanRight (transition_of_goes h) n p a

theorem scan_back {q : Nat} (h : Goes q true true false q) (n a p : V) :
    Runs (back q a (ones n p)) (back q (ones n a) p) :=
  .scanLeft (transition_of_goes h) n p a

noncomputable def block (v t : V) := ones (v+1) (z t)
noncomputable def crossed (v p : V) := z (ones (v+1) p)
noncomputable def file (vs : List V) (t : V) := vs.foldr block t
noncomputable def crossedFile (vs : List V) (p : V) := vs.foldl (fun tail v => crossed v tail) p

theorem file_append (xs ys : List V) (t : V) :
    file (xs ++ ys) t = file xs (file ys t) := by simp [file,List.foldr_append]

private theorem selectBlocks {c : List Nat} (hc : Selector c) (pre : List V)
    (k : Nat) (bound : k + pre.length ≤ 10) (a p : V) :
    Runs (away (c.getD (k+pre.length) 0) (file pre a) p)
      (away (c.getD k 0) a (crossedFile pre p)) := by
  induction pre generalizing p with
  | nil => exact .refl _ _
  | cons v vs ih =>
    let i := k + vs.length
    have hi : i < 10 := by simp only [List.length_cons] at bound; dsimp [i]; omega
    have rows := hc ⟨i,hi⟩
    change Runs (away (c.getD (i+1) 0) (ones (v+1) (z (file vs a))) p) _
    exact (scan_away rows.2 _ _ _).trans ((outward rows.1 _ _).trans (ih (by omega) _))

private theorem selectRegister {c : List Nat} (hc : Selector c) (pre : List V)
    (bound : pre.length + 2 ≤ 10) (a p : V) :
    Runs (away (c.getD (pre.length+2) 0) (z (z (file pre a))) p)
      (away (c.getD 0 0) a (crossedFile pre (z (z p)))) := by
  have h := selectBlocks hc pre 0 (by omega) a (z (z p))
  rw [Nat.zero_add] at h
  exact (outward (hc ⟨pre.length+1,by omega⟩).1 _ _).trans
    ((outward (hc ⟨pre.length,by omega⟩).1 _ _).trans h)

private theorem markerOne (a p : V) :
    Runs (back 126 (z a) (o p)) (back 126 (z (o a)) p) := by
  have run (b : Bool) : OpenTuring.PartialRun.advance (Window.step I0_387.offsetMachine) (Window.mk 126 [b] [true,false]) 5 =
      some ⟨126,[],[b,false,true]⟩ := by cases b <;> decide +kernel
  obtain ⟨b,h⟩ := modelPush_split p
  rw [←h]
  simpa only [back,modelFromLeft_push,modelWindow,List.foldr_cons,List.foldr_nil] using
    (ModelReaches.window (run b) (modelDiv p 2) a)

private theorem separator (a p : V) :
    Runs (back 126 (z a) (z (o p))) (back 126 (z (o (z a))) p) := by
  have run (b : Bool) : OpenTuring.PartialRun.advance (Window.step I0_387.offsetMachine) (Window.mk 126 [true,b] [false,false]) 4 =
      some ⟨126,[],[b,false,true,false]⟩ := by cases b <;> decide +kernel
  obtain ⟨b,h⟩ := modelPush_split p
  rw [←h]
  simpa only [back,modelFromLeft_push,modelWindow,List.foldr_cons,List.foldr_nil] using
    (ModelReaches.window (run b) (modelDiv p 2) a)

private theorem gate (a p : V) :
    Runs (back 126 (z a) (z (z (o p)))) (back 147 (o (z (z a))) (o p)) := by
  have run : OpenTuring.PartialRun.advance (Window.step I0_387.offsetMachine) (Window.mk 126 [false,true] [false,false]) 2 =
      some ⟨147,[],[true,true,false,false]⟩ := by decide +kernel
  simpa only [back,modelFromLeft_push,modelWindow,List.foldr_cons,List.foldr_nil] using
    (ModelReaches.window run p a)

private theorem bubble (n a p : V) :
    Runs (back 126 (z a) (ones n p)) (back 126 (z (ones n a)) p) := by
  let path (j : V) := back 126 (z (ones j a)) (ones (n-j) p)
  have defined : 𝚺ᴬ₁-Function₁[V] path := by
    dsimp only [path,back,z,ones,modelPush,modelFromLeft,modelConfig,modelDiv,modelRem]
    definability
  have advance (j : V) (before : j < n) : Runs (path j) (path (j+1)) := by
    have remaining : n-j = (n-(j+1))+1 := by
      simpa only [zero_add,add_zero] using (sub_succ_add_succ before (0 : V)).symm
    dsimp only [path]
    rw [remaining,ones_succ,ones_succ]
    exact markerOne _ _
  simpa only [path,Arithmetic.sub_zero,Arithmetic.sub_self,ones_zero] using
    ModelReaches.follow defined advance n (le_refl n)

private theorem bubbleBlock (v a p : V) :
    Runs (back 126 (z a) (crossed v p)) (back 126 (z (block v a)) p) := by
  unfold crossed
  rw [ones_succ]
  refine (separator a _).trans ?_
  simpa only [ones_slide,block] using bubble v (o (z a)) p

private theorem bubbleFile (vs : List V) (a p : V) :
    Runs (back 126 (z a) (crossedFile vs p)) (back 126 (z (file vs a)) p) := by
  induction vs generalizing p with
  | nil => exact .refl _ _
  | cons v vs ih => exact (ih (crossed v p)).trans (bubbleBlock v (file vs a) p)

private theorem copyBlock (v a p : V) :
    Runs (away 93 (block v a) p) (away 108 a (o (ones (v+1) p))) :=
  (scan_away (q := 93) (by unfold Goes; decide +kernel) (v+1) (z a) p).trans
    (outward (q := 93) (t := 108) (b := false) (w := true)
      (by unfold Goes; decide +kernel) a _)

private theorem copySuffix (vs : List V) (p : V) :
    Runs (away 108 (file vs 0) (o p)) (back 126 (z (o (z (file vs 0)))) p) := by
  induction vs generalizing p with
  | nil =>
    have run (b : Bool) : OpenTuring.PartialRun.advance (Window.step I0_387.offsetMachine) (Window.mk 108 [true,b] [false,false]) 2 =
        some ⟨126,[],[b,false,true,false]⟩ := by cases b <;> decide +kernel
    obtain ⟨b,h⟩ := modelPush_split p
    rw [←h]
    simpa only [file,List.foldr_nil,away,back,modelFromLeft_push,modelWindow,List.foldr_cons,
      modelPush_false_zero] using (ModelReaches.window (run b) (modelDiv p 2) (0 : V))
  | cons v vs ih =>
    let a := file vs 0
    have enter : Runs (away 108 (o (ones v (z a))) (o p))
        (away 93 (ones v (z a)) (z (o p))) :=
      outward (by unfold Goes; decide +kernel) _ _
    have carry := outward (q := 93) (t := 108) (b := false) (w := true)
      (by unfold Goes; decide +kernel) a (ones v (z (o p)))
    change Runs (away 108 (ones (v+1) (z a)) (o p)) _
    rw [ones_succ]
    refine enter.trans ((scan_away (q := 93) (by unfold Goes; decide +kernel)
      v _ _).trans (carry.trans ((ih _).trans ((bubble v (o (z a)) _).trans ?_))))
    rw [ones_slide]
    exact separator (block v a) p

private theorem zeroGate (a p : V) :
    Runs (back 125 a (z (z p))) (back 109 (z (z a)) p) := by
  have run (b : Bool) : OpenTuring.PartialRun.advance (Window.step I0_387.offsetMachine) (Window.mk 125 [false,b] [false]) 2 =
      some ⟨109,[],[b,false,false]⟩ := by cases b <;> decide +kernel
  obtain ⟨b,h⟩ := modelPush_split p
  rw [←h]
  simpa only [back,modelFromLeft_push,modelWindow,List.foldr_cons,List.foldr_nil] using
    (ModelReaches.window (run b) (modelDiv p 2) a)

private theorem zeroBlock (v a p : V) :
    Runs (back 125 a (crossed v p)) (back 125 (block v a) p) := by
  have sep (t : V) : Runs (back 125 a (z (o t))) (back 125 (z a) (o t)) := by
    have run : OpenTuring.PartialRun.advance (Window.step I0_387.offsetMachine) (Window.mk 125 [true] [false]) 3 =
        some ⟨125,[],[true,false]⟩ := by decide +kernel
    simpa only [back,modelFromLeft_push,modelWindow,List.foldr_cons,List.foldr_nil] using
      (ModelReaches.window run t a)
  have scan := scan_back (q := 125) (by unfold Goes; decide +kernel) (v+1) (z a) p
  rw [ones_succ] at scan
  have run := (sep (ones v p)).trans scan
  simpa only [crossed,block,ones_succ] using run

private theorem zeroFile (vs : List V) (a p : V) :
    Runs (back 125 a (crossedFile vs p)) (back 125 (file vs a) p) := by
  induction vs generalizing p with
  | nil => exact .refl _ _
  | cons v vs ih => exact (ih (crossed v p)).trans (zeroBlock v (file vs a) p)

theorem increment (pre post : List V) (bound : pre.length + 2 ≤ 10) (v p : V) :
    Runs (away (incChain.getD (pre.length+2) 0) (z (z (file (pre ++ v :: post) 0))) (o p))
      (back 147 (o (z (z (file (pre ++ (v+1) :: post) 0)))) (o p)) := by
  rw [file_append,file_append]
  let a := file post 0
  let tail := z (z (o p))
  refine (selectRegister inc_rows pre bound (block v a) (o p)).trans
    ((copyBlock v a _).trans ((copySuffix post _).trans ((bubble (v+1) (o (z a)) _).trans ?_)))
  rw [ones_slide]
  exact (bubbleFile pre (block (v+1) a) tail).trans (gate _ p)

theorem decrementZero (pre post : List V) (bound : pre.length + 2 ≤ 10) (p : V) :
    Runs (away (decChain.getD (pre.length+2) 0) (z (z (file (pre ++ 0 :: post) 0))) p)
      (back 109 (z (z (file (pre ++ 0 :: post) 0))) p) := by
  rw [file_append]
  let a := file post 0
  have start (y : V) : Runs (away 96 (o (z a)) y) (back 125 (o (z a)) y) := by
    have run (b : Bool) : OpenTuring.PartialRun.advance (Window.step I0_387.offsetMachine) (Window.mk 96 [b] [true,false]) 3 =
        some ⟨125,[],[b,true,false]⟩ := by cases b <;> decide +kernel
    obtain ⟨b,h⟩ := modelPush_split y
    rw [←h]
    simpa only [away,back,modelFromLeft_push,modelWindow,List.foldr_cons,List.foldr_nil] using
      (ModelReaches.window (run b) (modelDiv y 2) a)
  have start' (y : V) : Runs (away 96 (block 0 a) y) (back 125 (block 0 a) y) := by
    simpa only [block,zero_add,ones_one] using start y
  exact (selectRegister dec_rows pre bound (block 0 a) p).trans
    ((start' _).trans ((zeroFile pre (block 0 a) _).trans (zeroGate _ p)))

theorem decrementPositive (pre post : List V) (bound : pre.length + 2 ≤ 10) (v p : V) :
    Runs (away (decChain.getD (pre.length+2) 0) (z (z (file (pre ++ (v+1) :: post) 0))) (o p))
      (back 147 (o (z (z (file (pre ++ v :: post) 0)))) (o p)) := by
  rw [file_append,file_append]
  let a := file post 0
  have start (t y : V) : Runs (away 96 (o (o t)) y) (back 126 (z (o t)) y) := by
    have run (b : Bool) : OpenTuring.PartialRun.advance (Window.step I0_387.offsetMachine) (Window.mk 96 [b] [true,true]) 7 =
        some ⟨126,[],[b,false,true]⟩ := by cases b <;> decide +kernel
    obtain ⟨b,h⟩ := modelPush_split y
    rw [←h]
    simpa only [away,back,modelFromLeft_push,modelWindow,List.foldr_cons,List.foldr_nil] using
      (ModelReaches.window (run b) (modelDiv y 2) t)
  have start' (y : V) : Runs (away 96 (block (v+1) a) y) (back 126 (z (block v a)) y) := by
    simpa only [block,ones_succ] using start (ones v (z a)) y
  exact (selectRegister dec_rows pre bound (block (v+1) a) (o p)).trans
    ((start' _).trans ((bubbleFile pre (block v a) _).trans (gate _ p)))

end I0_387Native.Unary
