module
public import OpenTuring.Rewriting.Encoded.Contexts
@[expose] public section

open OpenTuring.Encoding.Words OpenTuring.Encoding.Words.Cantor

namespace OpenTuring.Rewriting.Encoded

/-- Replay the machine's raw prefix comparison, then consume both token
lists and compare the untouched suffixes. The raw comparison supplies zero
fields after exhaustion, and token matching requires real tokens. The
supplied lists may stop inside a subtree. -/
def acceptTokens (position old proposal : Nat) (left right : List Token) : Bool := Id.run do
  let some (a, b) := compareRawPrefix position old proposal | return false
  let some x := matchTokens left a | return false
  let some y := matchTokens right b | return false
  return x == y

/-- The whole-subterm instance of the token comparison. -/
def acceptMatched (n old proposal : Nat) (lhs rhs : RawTerm) : Bool :=
  acceptTokens n old proposal lhs.tokens rhs.tokens

theorem _root_.OpenTuring.Rewriting.RawTerm.not_empty (t : RawTerm) : t.tokens ≠ [] := by
  cases t
  simp

theorem _root_.OpenTuring.Rewriting.RawTerm.match_empty (t : RawTerm) : matchTokens t.tokens 0 = none := by
  cases t
  simp only [RawTerm.tokens_app, matchTokens_empty]

/-- A successful comparison rewrites a genuine subtree when the two local
words can be completed to related subtrees with the same exterior suffix. -/
theorem acceptTokens_sound {rel : RawTerm → RawTerm → Prop}
    (position proposal : Nat) (old : RawTerm) {left right : List Token}
    (nonempty : left ≠ [])
    (restore : ∀ (s : RawTerm) (outside tail : List Token), s.tokens ++ outside = left ++ tail →
      ∃ t : RawTerm, t.tokens ++ outside = right ++ tail ∧ rel s t)
    (accepted : acceptTokens position old.encode proposal left right = true) :
    ∃ (ctx : RawContext) (s t : RawTerm),
      old = ctx.fill s ∧ (ctx.fill t).encode = proposal ∧ rel s t := by
  change acceptTokens position (encodeTokens old.tokens 0) proposal left right = true at accepted
  cases hp : compareRawPrefix position (encodeTokens old.tokens 0) proposal with
  | none => simp [acceptTokens, hp] at accepted
  | some remainder =>
    obtain ⟨u, v⟩ := remainder
    obtain ⟨hu, hv⟩ := compareRawPrefix_incumbent old.tokens hp
    cases hleft : matchTokens left u with
    | none => simp [acceptTokens, hp, hleft] at accepted
    | some x =>
      cases hright : matchTokens right v with
      | none => simp [acceptTokens, hp, hleft, hright] at accepted
      | some y =>
        have same : x = y := by simpa [acceptTokens, hp, hleft, hright] using accepted
        have parsed := hleft
        rw [hu] at parsed
        obtain ⟨tail, split, hx⟩ := matchTokens_incumbent (old.tokens.drop position) parsed
        have inside : position < old.tokens.length := by
          by_cases outside : old.tokens.length ≤ position
          · rw [List.drop_eq_nil_of_le outside] at split
            exact False.elim (nonempty (List.append_eq_nil_iff.mp split.symm).1)
          · omega
        obtain ⟨ctx, subtree, fill, index⟩ := old.context_at position inside
        have dropped : old.tokens.drop position = subtree.tokens ++ ctx.parts.2 := by
          rw [← fill, ctx.tokens_fill, ← index, List.append_assoc, List.drop_left]
        have prefixEq : old.tokens.take position = ctx.parts.1 := by
          rw [← fill, ctx.tokens_fill, ← index, List.append_assoc, List.take_left]
        obtain ⟨out, hout, related⟩ := restore subtree ctx.parts.2 tail (dropped.symm.trans split)
        refine ⟨ctx, subtree, out, fill.symm, ?_, related⟩
        have hr := matchTokens_sound hright
        have hproposal := hv (Nat.le_of_lt inside)
        rw [prefixEq, ← hr, ← same, hx] at hproposal
        rw [RawTerm.encode, ctx.tokens_fill, List.append_assoc, hout,
          encodeTokens_append, encodeTokens_append]
        exact hproposal.symm

/-- Every accepted candidate with two complete terms replaces a genuine subtree. -/
theorem acceptMatched_sound (n proposal : Nat) (old lhs rhs : RawTerm)
    (accepted : acceptMatched n (encodeTokens old.tokens 0) proposal lhs rhs = true) :
    ∃ ctx : RawContext,
      ctx.fill lhs = old ∧ encodeTokens (ctx.fill rhs).tokens 0 = proposal := by
  have complete (s : RawTerm) (outside tail : List Token)
      (eq : s.tokens ++ outside = lhs.tokens ++ tail) :
      ∃ t : RawTerm, t.tokens ++ outside = rhs.tokens ++ tail ∧ s = lhs ∧ t = rhs := by
    obtain ⟨rfl, rfl⟩ := RawTerm.prefix_unique eq
    exact ⟨rhs, rfl, rfl, rfl⟩
  obtain ⟨ctx, _, _, fill, code, rfl, rfl⟩ :=
    acceptTokens_sound n proposal old lhs.not_empty complete accepted
  exact ⟨ctx, fill.symm, code⟩

/-- Every ground replacement fits the same numeric test. -/
theorem acceptMatched_complete (ctx : RawContext) (lhs rhs : RawTerm) :
    acceptMatched ctx.parts.1.length (encodeTokens (ctx.fill lhs).tokens 0)
      (encodeTokens (ctx.fill rhs).tokens 0) lhs rhs = true := by
  simp only [ctx.tokens_fill, List.append_assoc, encodeTokens_append, acceptMatched, acceptTokens,
    compareRawPrefix_encoded, matchTokens_encoded, beq_self_eq_true, Id.run_pure]

end OpenTuring.Rewriting.Encoded
