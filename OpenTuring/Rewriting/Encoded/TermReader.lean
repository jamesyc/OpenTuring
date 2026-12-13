module
public import OpenTuring.Rewriting.Encoded.TermWords
public import OpenTuring.Encoding.Words.Cantor
@[expose] public section

open OpenTuring.Encoding.Words OpenTuring.Encoding.Words.Cantor

namespace OpenTuring.Rewriting

/-- Encode the entire term as a numerical word with no trailing tokens. -/
def RawTerm.encode (term : RawTerm) : Nat := encodeTokens term.tokens 0

/-- A parser for a sequence of complete terms. It processes only the first
complete terms and leaves the remaining word intact. -/
def parseForest : Nat → Nat → Nat → Option (List RawTerm × Nat)
  | _, 0, code => some ([], code)
  | 0, _ + 1, _ => none
  | fuel + 1, count + 1, code => do
    let (tok, body) ← readToken code
    let (children, suffix) ← parseForest fuel tok.arity body
    let (siblings, tail) ← parseForest fuel count suffix
    return (RawTerm.app tok.tag children :: siblings, tail)

theorem parseForest_sound {fuel count code : Nat} {ts : List RawTerm} {tail : Nat}
    (h : parseForest fuel count code = some (ts, tail)) :
    ts.length = count ∧ encodeTokens (ts.flatMap RawTerm.tokens) tail = code := by
  induction fuel generalizing count code ts tail with
  | zero =>
    cases count with
    | zero =>
      simp [parseForest] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
    | succ count => simp [parseForest] at h
  | succ fuel ih =>
    cases count with
    | zero =>
      simp [parseForest] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
    | succ count =>
      cases hr : readToken code with
      | none => simp [parseForest, hr] at h
      | some read =>
        rcases read with ⟨tok, body⟩
        cases hChildren : parseForest fuel tok.arity body with
        | none => simp [parseForest, hr, hChildren] at h
        | some subtree =>
          rcases subtree with ⟨children, suffix⟩
          cases hSiblings : parseForest fuel count suffix with
          | none => simp [parseForest, hr, hChildren, hSiblings] at h
          | some siblings =>
            rcases siblings with ⟨siblings, remaining⟩
            simp [parseForest, hr, hChildren, hSiblings] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hc, hBody⟩ := ih hChildren
            obtain ⟨hs, hSuffix⟩ := ih hSiblings
            constructor
            · simp only [List.length_cons, hs]
            · simp only [List.flatMap_cons, RawTerm.tokens_app, List.cons_append, encodeTokens,
                encodeTokens_append, hSuffix, hBody, hc]
              exact readToken_sound hr

theorem parseForest_complete (fuel : Nat) (ts : List RawTerm) (tail : Nat)
    (bound : (ts.flatMap RawTerm.tokens).length ≤ fuel) :
    parseForest fuel ts.length (encodeTokens (ts.flatMap RawTerm.tokens) tail) = some (ts, tail) := by
  induction fuel generalizing ts tail with
  | zero =>
    cases ts with
    | nil => rfl
    | cons t ts =>
      cases t with
      | app tag children =>
        simp only [List.flatMap_cons, RawTerm.tokens_app, List.cons_append, List.length_cons] at bound
        omega
  | succ fuel ih =>
    cases ts with
    | nil => rfl
    | cons t siblings =>
      cases t with
      | app tag children =>
        simp only [List.flatMap_cons, RawTerm.tokens_app, List.cons_append, List.length_cons,
          List.length_append] at bound
        have hChildren := ih children (encodeTokens (siblings.flatMap RawTerm.tokens) tail) (by omega)
        have hSiblings := ih siblings tail (by omega)
        let rest := encodeTokens (siblings.flatMap RawTerm.tokens) tail
        let body := encodeTokens (children.flatMap RawTerm.tokens) rest
        have read : readToken (OpenTuring.Encoding.Pairing.Cantor.pair (children.length + 1) (OpenTuring.Encoding.Pairing.Cantor.pair tag body)) =
            some (⟨children.length, tag⟩, body) := readToken_encode ⟨children.length, tag⟩ body
        simp only [List.length_cons, List.flatMap_cons, RawTerm.tokens_app, List.cons_append,
          encodeTokens, encodeTokens_append, parseForest, show
            readToken (OpenTuring.Encoding.Pairing.Cantor.pair (children.length + 1) (OpenTuring.Encoding.Pairing.Cantor.pair tag
              (encodeTokens (children.flatMap RawTerm.tokens)
                (encodeTokens (siblings.flatMap RawTerm.tokens) tail)))) =
              some (⟨children.length, tag⟩, body) from read]
        simp [body, rest, hChildren, hSiblings]

/-- Read one tree and return its unused suffix. -/
def readTreePrefix (code : Nat) : Option (RawTerm × Nat) :=
  match parseForest code 1 code with
  | some ([t], rest) => some (t, rest)
  | _ => none

theorem readTreePrefix_complete (t : RawTerm) (remaining : Nat) :
    readTreePrefix (encodeTokens t.tokens remaining) = some (t, remaining) := by
  have b := encodeTokens_bound t.tokens remaining
  have h := parseForest_complete (encodeTokens t.tokens remaining) [t] remaining (by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    omega)
  simp only [List.length_cons, List.length_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h
  simp only [readTreePrefix, h]

theorem readTreePrefix_sound {code remaining : Nat} {t : RawTerm}
    (h : readTreePrefix code = some (t, remaining)) :
    encodeTokens t.tokens remaining = code := by
  unfold readTreePrefix at h
  cases hp : parseForest code 1 code with
  | none => simp [hp] at h
  | some parsed =>
    obtain ⟨trees, rest⟩ := parsed
    cases trees with
    | nil => simp [hp] at h
    | cons tree siblings =>
      cases siblings with
      | cons other others => simp [hp] at h
      | nil =>
        simp [hp] at h
        obtain ⟨rfl, rfl⟩ := h
        simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using (parseForest_sound hp).2

/-- Decode exactly one tree, consuming the entire word. -/
def decodeTree (code : Nat) : Option RawTerm :=
  match readTreePrefix code with
  | some (t, 0) => some t
  | _ => none

theorem decodeTree_eq_some_iff {code : Nat} {t : RawTerm} :
    decodeTree code = some t ↔ t.encode = code := by
  constructor
  · intro success
    unfold decodeTree at success
    split at success
    · rename_i tree parsed
      cases success
      exact readTreePrefix_sound parsed
    · contradiction
  · rintro rfl
    unfold decodeTree
    rw [show readTreePrefix t.encode = some (t, 0) from readTreePrefix_complete t 0]
    rfl

theorem RawTerm.prefix_unique {x y : RawTerm} {xs ys : List Token}
    (eq : x.tokens ++ xs = y.tokens ++ ys) : x = y ∧ xs = ys := by
  have hCode := congrArg (fun word => encodeTokens word 0) eq
  simp only [encodeTokens_append] at hCode
  have hRead := congrArg readTreePrefix hCode
  simp only [readTreePrefix_complete, Option.some.injEq, Prod.mk.injEq] at hRead
  exact ⟨hRead.1, encodeTokens_injective hRead.2⟩

/-- Equal numerical words decode to the same tree. -/
theorem RawTerm.encode_injective : Function.Injective RawTerm.encode := by
  intro s t eq
  have decoded := congrArg readTreePrefix eq
  simpa only [RawTerm.encode, readTreePrefix_complete, Option.some.injEq, Prod.mk.injEq, and_true]
    using decoded

end OpenTuring.Rewriting
