module
public import OpenTuring.Rewriting.Encoded.TermReader
@[expose] public section

open OpenTuring.Encoding.Words

namespace OpenTuring.Rewriting

/-- If the verifier matched a complete term at a token boundary, the
matched term is the subtree at that boundary, with the same suffix. -/
theorem RawTerm.context_of_slice (term subtree : RawTerm) (before after : List Token)
    (h : term.tokens = before ++ subtree.tokens ++ after) :
    ∃ (ctx : RawContext), ctx.fill subtree = term ∧ ctx.parts = (before, after) := by
  have len : before.length < term.tokens.length := by
    cases subtree with
    | app tag children =>
      rw [h, RawTerm.tokens_app]
      simp only [List.length_append, List.length_cons]
      omega
  obtain ⟨ctx, child, hContext, hLength⟩ := term.context_at before.length len
  have eqWords := ctx.tokens_fill child
  rw [hContext, h] at eqWords
  simp only [List.append_assoc] at eqWords
  obtain ⟨hBefore, hRemaining⟩ := List.append_inj eqWords hLength.symm
  obtain ⟨hSub, hAfter⟩ := RawTerm.prefix_unique hRemaining
  exact ⟨ctx, by rw [hSub]; exact hContext, Prod.ext hBefore.symm hAfter.symm⟩

end OpenTuring.Rewriting
