module
public import OpenTuring.Calculus.CGB2.Named.Tait.Translation
@[expose] public section

namespace OpenTuring.Calculus.CGB2.Named.Tait
open OpenTuring.ClassicalProof.Named
open OpenTuring.Internal OpenTuring.Internal.Tait OpenTuring.Halting
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

private theorem term_quote {n : Nat} (labels : Fin n → Nat) (e : Nat)
    (reads : ∀ i : Fin n, e.[i.val] = labels i) (t : ClosedSemiterm ℒₛₑₜ n) :
    tlab e 0 (Rew.emb t) = termName labels t := by
  cases t with
  | bvar i => simpa [tlab,termName] using reads i
  | fvar i => exact nomatch i
  | func f _ => exact nomatch f

private theorem atom_quote {n k : Nat} (labels : Fin n → Nat) (e : Nat)
    (reads : ∀ i : Fin n, e.[i.val] = labels i)
    (r : (ℒₛₑₜ).Rel k) (v : Fin k → ClosedSemiterm ℒₛₑₜ n) :
    sourceCode (atomName labels r v) = atomX e 0 r (fun i => Rew.emb (v i)) := by
  match k,r with
  | 2,.eq => simp [atomName,atomX,term_quote labels e reads,source_equality,atomL]
  | 2,.mem => simp [atomName,atomX,term_quote labels e reads,source_membership]

private theorem reads_cons {n : Nat} {labels : Fin n → Nat} {e : Nat}
    (reads : ∀ i : Fin n, e.[i.val] = labels i) (x : Nat) :
    ∀ i : Fin (n+1), (x ∷ e).[i.val] = (x :> labels) i := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simpa using reads j

/-- The external named syntax and the internal formula compiler use the
same variable labels and logical constructors. -/
theorem translate_quote {n : Nat} (θ : Semisentence ℒₛₑₜ n) :
    ∀ (labels : Fin n → Nat) (d e : Nat), (∀ i : Fin n, e.[i.val] = labels i) →
    sourceCode (translate labels d θ).1 = (trX 0 0 e d (Rewriting.emb θ)).1 ∧
    sourceCode (translate labels d θ).2 = (trX 0 0 e d (Rewriting.emb θ)).2 := by
  induction θ using Semiformula.rec' with
  | hverum => intro labels d e reads; exact ⟨rfl,rfl⟩
  | hfalsum => intro labels d e reads; exact ⟨rfl,rfl⟩
  | hrel r v =>
    intro labels d e reads
    have h := atom_quote labels e reads r v
    exact ⟨h,congrArg cneg h⟩
  | hnrel r v =>
    intro labels d e reads
    have h := atom_quote labels e reads r v
    exact ⟨congrArg cneg h,h⟩
  | hand p q hp hq =>
    intro labels d e reads
    rcases hp labels d e reads with ⟨hp₁,hp₂⟩
    rcases hq labels d e reads with ⟨hq₁,hq₂⟩
    exact And.intro (congrArg₂ cand hp₁ hq₁)
      (congrArg cneg (congrArg₂ cand hp₁ hq₁))
  | hor p q hp hq =>
    intro labels d e reads
    rcases hp labels d e reads with ⟨hp₁,hp₂⟩
    rcases hq labels d e reads with ⟨hq₁,hq₂⟩
    exact And.intro (congrArg cneg (congrArg₂ cand hp₂ hq₂))
      (congrArg₂ cand hp₂ hq₂)
  | hall p hp =>
    intro labels d e reads
    rcases hp (xlab 0 d :> labels) (d+1) (xlab 0 d ∷ e) (reads_cons reads _) with ⟨hp₁,hp₂⟩
    simpa [translate,trX,sourceCode] using And.intro (congrArg (all (xlab 0 d)) hp₁)
      (congrArg cneg (congrArg (all (xlab 0 d)) hp₁))
  | hexs p hp =>
    intro labels d e reads
    rcases hp (xlab 0 d :> labels) (d+1) (xlab 0 d ∷ e) (reads_cons reads _) with ⟨hp₁,hp₂⟩
    simpa [translate,trX,sourceCode] using And.intro
      (congrArg cneg (congrArg (all (xlab 0 d)) hp₂)) (congrArg (all (xlab 0 d)) hp₂)

theorem sentence_quote (θ : Sentence ℒₛₑₜ) :
    sourceCode (sentence θ) = chiS 0 (⌜θ⌝ : Nat) := by
  rw [chiS_quote]
  exact (translate_quote θ Fin.elim0 0 0 (fun i => Fin.elim0 i)).1

/-- Both compilers agree by ordinary finite proofs of the native calculus. -/
theorem compilation_sentence (θ : Sentence ℒₛₑₜ) :
    OpenTuring.ClassicalProof.Named.CGB2Proof (OpenTuring.ClassicalProof.Named.cI (CGB2Recode.recode (chiS 0 (⌜θ⌝ : Nat))) (toCGB2 (named θ))) ∧
    OpenTuring.ClassicalProof.Named.CGB2Proof (OpenTuring.ClassicalProof.Named.cI (toCGB2 (named θ)) (CGB2Recode.recode (chiS 0 (⌜θ⌝ : Nat)))) := by
  rw [← sentence_quote]
  exact compilation (sentence_supported θ)

end OpenTuring.Calculus.CGB2.Named.Tait
