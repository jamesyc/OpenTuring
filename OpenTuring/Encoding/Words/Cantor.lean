module

public import OpenTuring.Encoding.Words
public import OpenTuring.Encoding.Pairing.Cantor

/-! Cantor serialization for numerical proof replay.

The arithmetic encoding grows rapidly: ten arity-zero, tag-zero tokens
encoded with zero tail occupy 148727 bits (the encoded natural's `log2 + 1`).
Keep ordinary word operations on `List Token` and term operations on trees.
Use Cantor words at interfaces that require a numerical representation.
-/

@[expose] public section

namespace OpenTuring.Encoding.Words.Cantor

/-- Put token fields in front of an arbitrary remaining integer stream. -/
def encodeTokens : List Token → Nat → Nat
  | [], tail => tail
  | tok :: tokens, tail => OpenTuring.Encoding.Pairing.Cantor.pair (tok.arity + 1)
      (OpenTuring.Encoding.Pairing.Cantor.pair tok.tag (encodeTokens tokens tail))

theorem encodeTokens_append (xs ys : List Token) (tail : Nat) :
    encodeTokens (xs ++ ys) tail = encodeTokens xs (encodeTokens ys tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, encodeTokens, ih]

theorem encodeTokens_bound (xs : List Token) (tail : Nat) : tail + xs.length ≤ encodeTokens xs tail := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons tok xs ih =>
    have first := OpenTuring.Encoding.Pairing.Cantor.right_lt_of_left_pos (a := tok.arity + 1) (by omega)
      (OpenTuring.Encoding.Pairing.Cantor.pair tok.tag (encodeTokens xs tail))
    have second := OpenTuring.Encoding.Pairing.Cantor.right_le tok.tag (encodeTokens xs tail)
    simp only [List.length_cons, encodeTokens]
    omega

/-- The raw two-field pop used by the context loop, with 0 permitted
as a biased arity. An exhausted word pops as three zeros. -/
structure RawFields where
  arityField : Nat
  tag : Nat
  rest : Nat

def rawFields (code : Nat) : RawFields :=
  let first := OpenTuring.Encoding.Pairing.Cantor.unpair code
  let second := OpenTuring.Encoding.Pairing.Cantor.unpair first.2
  ⟨first.1, second.1, second.2⟩

theorem rawFields_encode (tok : Token) (tail : Nat) :
    rawFields (OpenTuring.Encoding.Pairing.Cantor.pair (tok.arity + 1) (OpenTuring.Encoding.Pairing.Cantor.pair tok.tag tail)) =
      ⟨tok.arity + 1, tok.tag, tail⟩ := by
  simp only [rawFields, OpenTuring.Encoding.Pairing.Cantor.unpair_pair]

theorem rawFields_rebuild (code : Nat) :
    let r := rawFields code
    OpenTuring.Encoding.Pairing.Cantor.pair r.arityField (OpenTuring.Encoding.Pairing.Cantor.pair r.tag r.rest) = code := by
  simp only [rawFields, OpenTuring.Encoding.Pairing.Cantor.pair_unpair]

theorem rawFields_zero : rawFields 0 = ⟨0, 0, 0⟩ := rfl

def readToken (code : Nat) : Option (Token × Nat) :=
  let fields := rawFields code
  if fields.arityField = 0 then none else some (⟨fields.arityField - 1, fields.tag⟩, fields.rest)

theorem readToken_encode (tok : Token) (tail : Nat) :
    readToken (OpenTuring.Encoding.Pairing.Cantor.pair (tok.arity + 1) (OpenTuring.Encoding.Pairing.Cantor.pair tok.tag tail)) = some (tok, tail) := by
  rw [readToken, rawFields_encode tok tail]
  simp

theorem readToken_sound {code tail : Nat} {tok : Token}
    (h : readToken code = some (tok, tail)) :
    OpenTuring.Encoding.Pairing.Cantor.pair (tok.arity + 1) (OpenTuring.Encoding.Pairing.Cantor.pair tok.tag tail) = code := by
  simp only [readToken] at h
  split at h
  · contradiction
  · rename_i nonzero
    cases h
    simp only
    have hPos : (rawFields code).arityField - 1 + 1 = (rawFields code).arityField := by omega
    rw [hPos]
    exact rawFields_rebuild code

theorem encodeTokens_nonzero (t : Token) (rest : List Token) :
    0 < encodeTokens (t :: rest) 0 := OpenTuring.Encoding.Pairing.Cantor.positive_left (by omega) _

theorem encodeTokens_injective {a b : List Token} (h : encodeTokens a 0 = encodeTokens b 0) : a = b := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => rfl
      | cons t rest =>
          have := encodeTokens_nonzero t rest
          change 0 = encodeTokens (t :: rest) 0 at h
          omega
  | cons t rest ih =>
      cases b with
      | nil =>
          have := encodeTokens_nonzero t rest
          change encodeTokens (t :: rest) 0 = 0 at h
          omega
      | cons u tail =>
          rw [encodeTokens, encodeTokens] at h
          obtain ⟨arity, fields⟩ := OpenTuring.Encoding.Pairing.Cantor.pair_eq h
          obtain ⟨tag, codes⟩ := OpenTuring.Encoding.Pairing.Cantor.pair_eq fields
          have : t = u := by
            cases t
            cases u
            simp only at arity tag
            congr <;> omega
          rw [this, ih codes]

/-- Compare exactly the requested number of encoded tokens. A zero arity
field signals exhaustion or an invalid token, so a positive count fails there.
Remaining suffixes are returned without inspecting them. -/
def comparePrefix : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, left, right => some (left, right)
  | n + 1, left, right => do
    let (a, left) ← readToken left
    let (b, right) ← readToken right
    if a = b then comparePrefix n left right else none

/-- On words that encode complete token lists, checked comparison is exactly
list comparison, followed by encoding the two resulting suffixes. -/
theorem comparePrefix_encode (n : Nat) (xs ys : List Token) :
    comparePrefix n (encodeTokens xs 0) (encodeTokens ys 0) =
      (Words.comparePrefix n xs ys).map
        (fun (left, right) => (encodeTokens left 0, encodeTokens right 0)) := by
  induction n generalizing xs ys with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => simp [comparePrefix, Words.comparePrefix, encodeTokens, show readToken 0 = none from rfl]
    | cons x xs =>
      cases ys with
      | nil =>
        simp [comparePrefix, Words.comparePrefix, encodeTokens, readToken_encode x (encodeTokens xs 0),
          show readToken 0 = none from rfl]
      | cons y ys =>
        by_cases h : x = y
        · subst y
          simp [comparePrefix, Words.comparePrefix, encodeTokens, readToken_encode x (encodeTokens xs 0),
            readToken_encode x (encodeTokens ys 0), ih]
        · simp [comparePrefix, Words.comparePrefix, encodeTokens, readToken_encode x (encodeTokens xs 0),
            readToken_encode y (encodeTokens ys 0), h]

/-- Checked numerical success with the given encoded suffixes is equivalent
to strict list success with exactly those suffixes. -/
theorem comparePrefix_encode_iff (n : Nat) (xs ys left right : List Token) :
    comparePrefix n (encodeTokens xs 0) (encodeTokens ys 0) =
      some (encodeTokens left 0, encodeTokens right 0) ↔
    Words.comparePrefix n xs ys = some (left, right) := by
  rw [comparePrefix_encode]
  cases Words.comparePrefix n xs ys with
  | none => simp
  | some suffixes =>
    obtain ⟨a, b⟩ := suffixes
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    exact ⟨fun h => ⟨encodeTokens_injective h.1, encodeTokens_injective h.2⟩,
      fun h => ⟨congrArg (fun ts => encodeTokens ts 0) h.1,
        congrArg (fun ts => encodeTokens ts 0) h.2⟩⟩

/-- Replay the machine's raw field comparison. A zero word repeatedly supplies
zero arity/tag fields. Unlike checked comparison, this can succeed after
exhaustion and preserves the machine's behavior on malformed words. -/
def compareRawPrefix : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, left, right => some (left, right)
  | n + 1, left, right =>
    let a := rawFields left
    let b := rawFields right
    if a.arityField = b.arityField ∧ a.tag = b.tag then compareRawPrefix n a.rest b.rest else none

theorem compareRawPrefix_encoded (xs : List Token) (left right : Nat) :
    compareRawPrefix xs.length (encodeTokens xs left) (encodeTokens xs right) = some (left, right) := by
  induction xs with
  | nil => rfl
  | cons tok xs ih =>
    simpa only [List.length_cons, encodeTokens, compareRawPrefix, rawFields_encode, true_and,
      ↓reduceIte] using ih

/-- On a canonical incumbent, a successful common-prefix scan either
consumes a genuine prefix or exhausts the incumbent. -/
theorem compareRawPrefix_incumbent {n proposed a b : Nat} (xs : List Token)
    (h : compareRawPrefix n (encodeTokens xs 0) proposed = some (a, b)) :
    a = encodeTokens (xs.drop n) 0 ∧
      (n ≤ xs.length → proposed = encodeTokens (xs.take n) b) := by
  induction n generalizing xs proposed a b with
  | zero =>
    simp only [compareRawPrefix, Option.some.injEq, Prod.mk.injEq] at h
    simpa only [List.drop_zero, List.take_zero, encodeTokens] using
      And.intro h.1.symm (fun _ : 0 ≤ xs.length => h.2)
  | succ n ih =>
    cases xs with
    | nil =>
      simp only [compareRawPrefix] at h
      split at h
      · have hRest : (rawFields (encodeTokens [] 0)).rest = 0 := rfl
        rw [hRest] at h
        obtain ⟨hl, _⟩ := ih [] h
        exact ⟨by simpa only [List.drop_nil] using hl, fun bound => by simp at bound⟩
      · contradiction
    | cons tok xs =>
      simp only [encodeTokens, compareRawPrefix, rawFields_encode] at h
      split at h
      next eq =>
        obtain ⟨hl, hr⟩ := ih xs h
        refine ⟨hl, ?_⟩
        intro bound
        have hRest := hr (by simp only [List.length_cons] at bound; omega)
        have hCode := rawFields_rebuild proposed
        simp only at hCode
        simp only [List.take_succ_cons, encodeTokens]
        rw [← hRest, eq.1, eq.2]
        exact hCode.symm
      next _ => contradiction

def matchTokens : List Token → Nat → Option Nat
  | [], code => some code
  | expected :: pattern, code => do
    let (actual, rest) ← readToken code
    if actual = expected then matchTokens pattern rest else none

theorem matchTokens_encoded (ts : List Token) (tail : Nat) :
    matchTokens ts (encodeTokens ts tail) = some tail := by
  induction ts with
  | nil => rfl
  | cons tok ts ih =>
    have h := readToken_encode tok (encodeTokens ts tail)
    simp [matchTokens, encodeTokens, h, ih]

theorem matchTokens_sound {ts : List Token} {code tail : Nat}
    (h : matchTokens ts code = some tail) : encodeTokens ts tail = code := by
  induction ts generalizing code with
  | nil => exact (Option.some.inj h).symm
  | cons tok ts ih =>
    cases hr : readToken code with
    | none => simp [matchTokens, hr] at h
    | some fields =>
      obtain ⟨hd, rest⟩ := fields
      by_cases eq : hd = tok
      · subst hd
        have hTail : matchTokens ts rest = some tail := by simpa [matchTokens, hr] using h
        simp only [encodeTokens, ih hTail]
        exact readToken_sound hr
      · simp [matchTokens, hr, eq] at h

theorem matchTokens_incumbent {ts : List Token} {tail : Nat} (xs : List Token)
    (h : matchTokens ts (encodeTokens xs 0) = some tail) :
    ∃ remaining, xs = ts ++ remaining ∧ tail = encodeTokens remaining 0 := by
  induction ts generalizing xs with
  | nil => exact ⟨xs, rfl, (Option.some.inj h).symm⟩
  | cons tok ts ih =>
    cases xs with
    | nil =>
      have empty : readToken 0 = none := rfl
      simp [encodeTokens, matchTokens, empty] at h
    | cons first xs =>
      have hr := readToken_encode first (encodeTokens xs 0)
      by_cases eq : first = tok
      · subst first
        have rest : matchTokens ts (encodeTokens xs 0) = some tail := by
          simpa [encodeTokens, matchTokens, hr] using h
        obtain ⟨remaining, shape, code⟩ := ih xs rest
        exact ⟨remaining, congrArg (List.cons tok) shape, code⟩
      · simp [encodeTokens, matchTokens, hr, eq] at h

theorem matchTokens_empty {b : Token} {ts : List Token} :
    matchTokens (b :: ts) 0 = none := by
  have empty : readToken 0 = none := rfl
  simp [matchTokens, empty]

end OpenTuring.Encoding.Words.Cantor
