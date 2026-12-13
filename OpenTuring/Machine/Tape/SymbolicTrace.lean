module
public import OpenTuring.Machine.Tape.Symbolic
public import OpenTuring.Machine.Fuel
@[expose] public section

namespace OpenTuring.Machine.Tape

open OpenTuring.Machine.Packed

/-- Place a fixed mark past any leading symbolic blocks of marks. -/
def insertOne : List Atom → List Atom
  | .rep i :: xs => .rep i :: insertOne xs
  | xs => .bit true :: xs

theorem WordReading.insertOne_sound {A : Type u} (W : WordReading A) (xs : List Atom) :
    W.eval (insertOne xs) = W.push true (W.eval xs) := by
  induction xs with
  | nil => exact W.eval_bit _ _
  | cons x xs ih =>
    cases x with
    | bit b => exact W.eval_bit _ _
    | rep i => simp only [insertOne, W.eval_block, ih, W.block_push]

theorem insertOne_pack (v) (xs : List Atom) :
    pack v (insertOne xs) = 2 * pack v xs + 1 := (packReading v).insertOne_sound xs

def normalizeSide : List Atom → List Atom
  | [] => []
  | .bit true :: xs => insertOne (normalizeSide xs)
  | .bit false :: xs =>
    match normalizeSide xs with
    | [] => []
    | a :: as => .bit false :: a :: as
  | .rep i :: xs => .rep i :: normalizeSide xs

theorem WordReading.normalizeSide_sound {A : Type u} (W : WordReading A) (xs : List Atom) :
    W.eval (normalizeSide xs) = W.eval xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | rep i => simp only [normalizeSide, W.eval_block, ih]
    | bit b =>
      cases b with
      | true => simp only [normalizeSide, W.insertOne_sound, W.eval_bit, ih]
      | false =>
        rw [W.eval_bit, ← ih]
        cases he : normalizeSide xs with
        | nil => simpa only [normalizeSide, he] using W.blank_zero.symm
        | cons a rest => simp only [normalizeSide, he, W.eval_bit]

theorem normalizeSide_pack (v) (xs : List Atom) : pack v (normalizeSide xs) = pack v xs :=
  (packReading v).normalizeSide_sound xs

def samePose (x y : WordConfig) : Bool :=
  x.q == y.q && x.right == y.right &&
  normalizeSide x.rear == normalizeSide y.rear && normalizeSide x.front == normalizeSide y.front

theorem samePose_decode {x y} (ok : samePose x y = true) (v : Nat → Nat) :
    x.decode v = y.decode v := by
  simp only [samePose, Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨⟨qs, dirs⟩, rears⟩, fronts⟩ := ok
  simp only [WordConfig.decode, qs, dirs, ← normalizeSide_pack v x.rear,
    ← normalizeSide_pack v x.front, rears, fronts, normalizeSide_pack]

/-- A finite symbolic trace can be interpreted both on natural tapes and inside PA. -/
inductive Trace (stepConfig : WordConfig → Option WordConfig) : WordConfig → WordConfig → Prop
  | refl (a) : Trace stepConfig a a
  | step : stepConfig a = some b → Trace stepConfig a b
  | same : samePose a b = true → Trace stepConfig a b
  | trans : Trace stepConfig a b → Trace stepConfig b c → Trace stepConfig a c

/-- A symbolic trace with a first symbolic step. -/
def FirstTrace (stepConfig : WordConfig → Option WordConfig) (a b : WordConfig) : Prop := ∃ t, stepConfig a = some t ∧ Trace stepConfig t b

variable {stepConfig : WordConfig → Option WordConfig}

theorem FirstTrace.trace {a b} (h : FirstTrace stepConfig a b) : Trace stepConfig a b :=
  let ⟨_,e,p⟩ := h
  .trans (.step e) p

theorem FirstTrace.trans {a b c} (h : FirstTrace stepConfig a b) (t : Trace stepConfig b c) : FirstTrace stepConfig a c :=
  let ⟨u,e,p⟩ := h
  ⟨u,e,p.trans t⟩

theorem Trace.interpret {relation : WordConfig → WordConfig → Prop}
    (refl : ∀ c, relation c c)
    (step : ∀ {a b}, stepConfig a = some b → relation a b)
    (same : ∀ {a b}, samePose a b = true → relation a b)
    (trans : ∀ {a b c}, relation a b → relation b c → relation a c)
    {a b} (h : Trace stepConfig a b) : relation a b := by
  induction h with
  | refl => exact refl _
  | step h => exact step h
  | same h => exact same h
  | trans _ _ x y => exact trans x y

/-- Interpret a finite symbolic trace on the standard tape. -/
theorem Trace.realizes {format : RowFormat} {machine : Machine format}
    (sound : ∀ {a b}, stepConfig a = some b → Realizes machine a b)
    {a b} (h : Trace stepConfig a b) : Realizes machine a b :=
  h.interpret Realizes.refl sound
    (fun eq v => ⟨0, by rw [samePose_decode eq v]; rfl⟩) Realizes.trans

/-- Symbolic trace cost adds native step counts. Pose changes have zero cost. -/
inductive TraceCost (stepConfig : WordConfig → Option WordConfig) (cost : WordConfig → Nat) :
    WordConfig → WordConfig → Nat → Prop
  | refl (a) : TraceCost stepConfig cost a a 0
  | step : stepConfig a = some b → TraceCost stepConfig cost a b (cost a)
  | same : samePose a b = true → TraceCost stepConfig cost a b 0
  | trans : TraceCost stepConfig cost a b m → TraceCost stepConfig cost b c n →
      TraceCost stepConfig cost a c (m + n)

theorem Trace.costed (cost : WordConfig → Nat) {a b} (path : Trace stepConfig a b) :
    ∃ n, TraceCost stepConfig cost a b n :=
  path.interpret (relation := fun x y => ∃ n, TraceCost stepConfig cost x y n)
    (fun a => ⟨0, .refl a⟩) (fun h => ⟨_, .step h⟩)
    (fun h => ⟨0, .same h⟩) (fun ⟨m, x⟩ ⟨n, y⟩ => ⟨m + n, x.trans y⟩)

theorem TraceCost.realizes {format : RowFormat} {machine : Machine format} {v : Nat → Nat}
    {stepCost : WordConfig → Nat}
    (sound : ∀ {a b}, stepConfig a = some b →
      OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step machine) (a.decode v) (stepCost a) = some (b.decode v))
    {a b n} (path : TraceCost stepConfig stepCost a b n) :
    OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step machine) (a.decode v) n = some (b.decode v) := by
  induction path with
  | refl => rfl
  | step h => exact sound h
  | same h => rw [samePose_decode h v]; rfl
  | trans _ _ hx hy => exact OpenTuring.PartialRun.advance_join hx hy

/-- A first symbolic operation gives native progress if its native cost is positive. -/
theorem FirstTrace.costed_positive {cost : WordConfig → Nat} {a b}
    (path : FirstTrace stepConfig a b) (positive : 0 < cost a) :
    ∃ n, 0 < n ∧ TraceCost stepConfig cost a b n := by
  obtain ⟨middle, first, rest⟩ := path
  obtain ⟨n, trace⟩ := rest.costed cost
  exact ⟨cost a + n, Nat.lt_of_lt_of_le positive (Nat.le_add_right ..),
    (TraceCost.step (cost := cost) first).trans trace⟩

/-- Lift an exact run through any map preserving successful symbolic steps. -/
theorem Trace.of_advance (embed : WordConfig → WordConfig)
    (preserves : ∀ {a b}, stepConfig a = some b → stepConfig (embed a) = some (embed b))
    {n c out} (ran : PartialRun.advance stepConfig c n = some out) :
    Trace stepConfig (embed c) (embed out) := by
  induction n generalizing c with
  | zero =>
    have eq : c = out := Option.some.inj ran
    subst out
    exact .refl _
  | succ n ih =>
    rw [PartialRun.advance_succ_left] at ran
    obtain ⟨middle, first, rest⟩ := Option.bind_eq_some_iff.mp ran
    exact .trans (.step (preserves first)) (ih rest)

/-- An after-first search yields a trace using the shared transition-budget executor. -/
theorem searchAfterFirst_trace {stop n c out}
    (found : PartialRun.searchAfterFirst stepConfig stop n c = some out) :
    Trace stepConfig c out := by
  obtain ⟨_, _, _, ran, _⟩ := PartialRun.searchAfterFirst_sound stepConfig stop found
  exact Trace.of_advance id (fun h => h) ran

/-- A bounded search yields a trace under any extension preserving successful steps. -/
theorem searchWithin_trace
    (frameStep : ∀ {a b}, stepConfig a = some b →
      ∀ l r, stepConfig (extend a l r) = some (extend b l r))
    {stop n c out} (found : PartialRun.searchWithin stepConfig stop n c = some out) (l r) :
    Trace stepConfig (extend c l r) (extend out l r) := by
  obtain ⟨_, _, ran, _⟩ := PartialRun.searchWithin_sound stepConfig stop found
  exact Trace.of_advance (fun a => extend a l r) (fun h => frameStep h l r) ran

end OpenTuring.Machine.Tape
