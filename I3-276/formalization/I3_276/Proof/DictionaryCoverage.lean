module
public import OpenTuring.Calculus.GuardedEquations.Search.DictionaryScan
@[expose] public section

open OpenTuring

open OpenTuring.Rewriting
open OpenTuring.Encoding.Words

namespace I3_276.PackedCaptures

open OpenTuring.Calculus.RelationEquations
open OpenTuring.Equational (scanRaw writeRaw scanRaw_writeRaw)

/-- The ordinary slots start at the right component, the right component of
the left component, and the unread suffix of the second scan. The guarded
slot starts at the original dictionary word. -/
def decode (word : Nat) : (List Token × List Token × List Token) × List Token :=
  let a := scanRaw 0 (OpenTuring.Encoding.Pairing.Cantor.unpair word).2 1
  let b := scanRaw 0 (OpenTuring.Encoding.Pairing.Cantor.unpair (OpenTuring.Encoding.Pairing.Cantor.unpair word).1).2 1
  let c := scanRaw 0 b.2 1
  let d := scanRaw 3 word 1
  ((a.1, b.1, c.1), d.1)

private theorem scan_written (offset : Nat) (t : RawTerm) (tail : Nat)
    (allowed : ∀ token ∈ t.tokens, offset ≤ token.tag) :
    scanRaw offset (writeRaw offset t.tokens tail) 1 = (t.tokens, tail) := by
  have h : ∀ token ∈ [t].flatMap RawTerm.tokens, offset ≤ token.tag := by
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using allowed
  simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
    List.length_nil, Nat.zero_add] using scanRaw_writeRaw offset [t] tail h

/-- Arbitrary a, b, c can be prescribed simultaneously. The caller also
chooses the suffix left after a, including the branch-selector bit. -/
theorem ordinary_coverage (a b c : RawTerm) (afterA : Nat) :
    ∃ word, (decode word).1 = (a.tokens, b.tokens, c.tokens) ∧
      (scanRaw 0 (OpenTuring.Encoding.Pairing.Cantor.unpair word).2 1).2 = afterA := by
  let cCode := writeRaw 0 c.tokens 0
  let bCode := writeRaw 0 b.tokens cCode
  let aCode := writeRaw 0 a.tokens afterA
  refine ⟨OpenTuring.Encoding.Pairing.Cantor.pair (OpenTuring.Encoding.Pairing.Cantor.pair 0 bCode) aCode, ?_⟩
  simp only [decode, OpenTuring.Encoding.Pairing.Cantor.unpair_pair, aCode, bCode, cCode,
    scan_written 0 a afterA (fun _ _ => Nat.zero_le _),
    scan_written 0 b (writeRaw 0 c.tokens 0) (fun _ _ => Nat.zero_le _),
    scan_written 0 c 0 (fun _ _ => Nat.zero_le _), and_self]

/-- Every individually guarded term is read by the fourth slot. -/
theorem guarded_coverage (d : RawTerm) (guard : OpenTuring.Calculus.RelationEquations.Guarded.Templates.Guarded d) :
    ∃ word, (decode word).2 = d.tokens := by
  exact ⟨writeRaw 3 d.tokens 0, congrArg Prod.fst (scan_written 3 d 0 guard)⟩

/-- A separated bundle of equations can be recovered from the two
projections, even when all four individual captures are correlated. -/
theorem separate_factors
    (ordinary : List Token × List Token × List Token → Prop)
    (guarded : List Token → Prop)
    (all : ∀ word, ordinary (decode word).1 ∧ guarded (decode word).2)
    (a b c d : RawTerm) (guard : OpenTuring.Calculus.RelationEquations.Guarded.Templates.Guarded d) :
    ordinary (a.tokens, b.tokens, c.tokens) ∧ guarded d.tokens := by
  obtain ⟨w, habc, _⟩ := ordinary_coverage a b c 0
  obtain ⟨v, hd⟩ := guarded_coverage d guard
  exact ⟨habc ▸ (all w).1, hd ▸ (all v).2⟩

end I3_276.PackedCaptures
