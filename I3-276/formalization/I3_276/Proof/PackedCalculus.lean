module
public import OpenTuring.Calculus.RelationEquations.Guarded.Dictionary
public import I3_276.Proof.DictionaryCoverage
public import OpenTuring.Calculus.GuardedEquations.Search.TrialChecker
@[expose] public section

open OpenTuring

open OpenTuring.Rewriting

namespace I3_276.PackedCaptures

open OpenTuring.Calculus.RelationEquations OpenTuring.Equational

/-- Adapt the packed reader to the four fields expected by the original
term parser. The third field starts immediately after the first term of b. -/
def coordinates (word : Nat) : Dictionary :=
  let a := (OpenTuring.Encoding.Pairing.Cantor.unpair word).2
  let b := (OpenTuring.Encoding.Pairing.Cantor.unpair (OpenTuring.Encoding.Pairing.Cantor.unpair word).1).2
  let c := (scanRaw 0 b 1).2
  ⟨a, b, c, word⟩

def fields (word : Nat) (i : Fin 4) : RawTerm := (coordinates word).capture i

private theorem terms_eq {x y : RawTerm} (h : x.tokens = y.tokens) : x = y :=
  (RawTerm.prefix_unique (xs := []) (ys := []) (by simpa only [List.append_nil] using h)).1

theorem fields_coverage : OpenTuring.Calculus.RelationEquations.Guarded.Dictionary.Coverage fields := by
  constructor
  · intro a b c
    obtain ⟨w,decoded,_⟩ := ordinary_coverage a b c 0
    have components := Prod.mk.inj decoded
    have rest := Prod.mk.inj components.2
    exact ⟨w,
      terms_eq (((coordinates w).capture_tokens 0).trans components.1),
      terms_eq (((coordinates w).capture_tokens 1).trans rest.1),
      terms_eq (((coordinates w).capture_tokens 2).trans rest.2)⟩
  · intro d hd
    obtain ⟨w,decoded⟩ := guarded_coverage d hd
    exact ⟨w,terms_eq (((coordinates w).capture_tokens 3).trans decoded)⟩
  · exact fun w => (coordinates w).capture_guarded

/-- In the reference signature the optimized dictionary induces the exact
original congruence. -/
theorem packed_proves_iff_derives (s t : RawTerm) :
    OpenTuring.Calculus.RelationEquations.Guarded.Dictionary.Proves fields s t ↔ Derives s t :=
  OpenTuring.Calculus.RelationEquations.Guarded.Dictionary.proves_iff_derives fields_coverage s t

end I3_276.PackedCaptures
