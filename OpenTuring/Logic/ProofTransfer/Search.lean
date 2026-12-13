module
public import Mathlib.Computability.RE
public import Mathlib.Data.Nat.Find
public import OpenTuring.Logic.ProofTransfer

/-! A compiler obtained by searching a decidable target proof relation.

The source decoder validates a code and extracts its unique conclusion. The
target checker and sentence translation are explicit computable functions.
Ordinary derivation preservation proves that the search terminates; it is not
used as an oracle by the algorithm. This construction concerns standard natural
numbers. It supplies no correctness theorem for nonstandard arithmetic codes.
-/
@[expose] public section

namespace OpenTuring.Logic.ProofTransfer

namespace ProofCompiler

/-- Translate a valid source code by enumerating target proof codes in increasing
order until one proves the translated conclusion. Invalid source codes map to
zero. The executable decoder and checker determine the computation; their
specifications and derivation preservation establish termination and correctness.

The decoder contract requires each valid source code to have one conclusion.
No efficiency bound or correctness in a nonstandard arithmetic model follows
from this standard-number search construction. -/
def bySearch {source target : Nat → Nat → Prop}
    (decode : Nat → Option Nat) (check : Nat → Nat → Bool) (sentence : Nat → Nat)
    (decode_computable : Computable decode) (check_computable : Computable₂ check)
    (sentence_computable : Computable sentence)
    (decode_correct : ∀ d p, decode d = some p ↔ source d p)
    (check_correct : ∀ e q, check e q = true ↔ target e q)
    (preserves : DerivationPreservation sentence
      (fun p => ∃ d, source d p) (fun q => ∃ e, target e q)) :
    ProofCompiler source target := by
  let candidate (d e : Nat) : Bool :=
    Option.casesOn (decode d) true (fun p => check e (sentence p))
  let decideCandidate : DecidableRel (fun d e => candidate d e = true) :=
    fun d e => decEq (candidate d e) true
  have candidate_computable : Computable₂ candidate :=
    (Computable.option_casesOn (decode_computable.comp Computable.fst) (Computable.const true)
      (check_computable.comp (Computable.snd.comp Computable.fst)
        (sentence_computable.comp Computable.snd)).to₂).to₂
  have total (d : Nat) : ∃ e, candidate d e = true := by
    cases h : decode d with
    | none => exact ⟨0, by simp [candidate, h]⟩
    | some p =>
      obtain ⟨e, he⟩ := preserves p ⟨d, (decode_correct d p).mp h⟩
      exact ⟨e, by simpa [candidate, h] using (check_correct e _).mpr he⟩
  let output (d : Nat) : Nat := @Nat.find (fun e => candidate d e = true) (decideCandidate d) (total d)
  have output_computable : Computable output := @Computable.find Nat _
    (fun d e => candidate d e = true) decideCandidate
    (ComputablePred.computable_iff.mpr ⟨_, candidate_computable, rfl⟩) total
  have output_correct (d p : Nat) (h : source d p) : target (output d) (sentence p) := by
    apply (check_correct _ _).mp
    simpa [output, candidate, (decode_correct d p).mpr h] using
      @Nat.find_spec (fun e => candidate d e = true) (decideCandidate d) (total d)
  exact ⟨sentence, output, sentence_computable, output_computable, output_correct⟩

/-- Rejected input does not start an unbounded target search. -/
@[simp] theorem bySearch_invalid {source target : Nat → Nat → Prop}
    {decode : Nat → Option Nat} {check : Nat → Nat → Bool} {sentence : Nat → Nat}
    (decode_computable : Computable decode) (check_computable : Computable₂ check)
    (sentence_computable : Computable sentence)
    (decode_correct : ∀ d p, decode d = some p ↔ source d p)
    (check_correct : ∀ e q, check e q = true ↔ target e q)
    (preserves : DerivationPreservation sentence
      (fun p => ∃ d, source d p) (fun q => ∃ e, target e q))
    {d : Nat} (invalid : decode d = none) :
    (bySearch decode check sentence decode_computable check_computable sentence_computable
      decode_correct check_correct preserves).proof d = 0 := by
  dsimp only [bySearch]
  apply (Nat.find_eq_zero _).mpr
  simp [invalid]

end ProofCompiler
end OpenTuring.Logic.ProofTransfer
