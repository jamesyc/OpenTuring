module
public import OpenTuring.Calculus.GuardedEquations.Search.DictionaryScan
public import OpenTuring.Rewriting.Encoded
@[expose] public section

open OpenTuring.Rewriting.Encoded
open OpenTuring.Rewriting
open OpenTuring.Encoding.Words OpenTuring.Encoding.Words.Cantor

namespace OpenTuring.Equational

open OpenTuring.Calculus.RelationEquations.Guarded.Templates

namespace Dictionary

def offset (slot : Fin 4) : Nat := if slot = 3 then 3 else 0

def coordinate (d : Dictionary) (slot : Fin 4) : Nat :=
  if slot = 0 then d.a else if slot = 1 then d.b else if slot = 2 then d.c else d.d

def capture (d : Dictionary) (slot : Fin 4) : RawTerm :=
  let tokens := (scanRaw (offset slot) (d.coordinate slot) 1).1
  ((readTreePrefix (encodeTokens tokens 0)).map Prod.fst).getD (.app (offset slot) [])

def ofTerms (terms : Fin 4 → RawTerm) : Dictionary :=
  let field (i : Fin 4) := writeRaw (offset i) (terms i).tokens 0
  ⟨field 0, field 1, field 2, field 3⟩

theorem capture_tokens (d : Dictionary) (slot : Fin 4) :
    (d.capture slot).tokens = (scanRaw (offset slot) (d.coordinate slot) 1).1 := by
  obtain ⟨trees, len, decoded, _⟩ := scanRaw_sound (offset slot) (d.coordinate slot) 1
  cases trees with
  | nil => contradiction
  | cons t tail =>
    have : tail = [] := by simpa using len
    subst tail
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at decoded
    simp only [capture, ← decoded, readTreePrefix_complete, Option.map_some, Option.getD_some]

theorem capture_guarded (d : Dictionary) : Guarded (d.capture 3) := by
  obtain ⟨trees, _, decoded, allowed⟩ := scanRaw_sound 3 d.d 1
  intro tok mem
  have seen : tok ∈ (scanRaw 3 d.d 1).1 := (capture_tokens d 3) ▸ mem
  exact allowed _ (decoded.symm ▸ seen)

/-- The R4/R5 fork inspects the unused suffix of slot a. Either branch
can be chosen while keeping the exact same substituted terms. -/
theorem capture_withTail (terms : Fin 4 → RawTerm) (safe : Guarded (terms 3)) (tail : Nat) :
    let d := { ofTerms terms with a := writeRaw 0 (terms 0).tokens tail }
    d.capture = terms ∧ (scanRaw 0 d.a 1).2 = tail := by
  let d := { ofTerms terms with a := writeRaw 0 (terms 0).tokens tail }
  have coords (i : Fin 4) : d.coordinate i =
      writeRaw (offset i) (terms i).tokens (if i = 0 then tail else 0) := by
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> rfl
  have decoded (i : Fin 4) : scanRaw (offset i) (d.coordinate i) 1 =
      ((terms i).tokens, if i = 0 then tail else 0) := by
    have allowed tok (mem : tok ∈ (terms i).tokens) : offset i ≤ tok.tag := by
      unfold offset
      split
      · rename_i h
        subst i
        exact safe tok mem
      · omega
    rw [coords i]
    simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_cons,
      List.length_nil] using scanRaw_writeRaw (offset i) [terms i] (if i = 0 then tail else 0)
        (by simpa using allowed)
  refine ⟨funext fun i => ?_, ?_⟩
  · change d.capture i = terms i
    simp only [capture, decoded, readTreePrefix_complete, Option.map_some, Option.getD_some]
  · simpa [offset, coordinate] using congrArg Prod.snd (decoded 0)

theorem capture_ofTerms (terms : Fin 4 → RawTerm) (safe : Guarded (terms 3)) :
    (ofTerms terms).capture = terms :=
  (capture_withTail terms safe 0).1

end Dictionary

def sides (eq : OpenTuring.Calculus.RelationEquations.Guarded.Templates.Equation) (reverse : Bool) : OpenTuring.Calculus.RelationEquations.Guarded.Templates.Equation :=
  if reverse then eq.swap else eq

/-- The numerical candidate test, with raw substitution words and canonical
biased arities in the incumbent and proposal. -/
def checkTrial (eq : OpenTuring.Calculus.RelationEquations.Guarded.Templates.Equation) (reverse : Bool) (position dictionary old next : Nat) : Bool :=
  let values := (Dictionary.decode dictionary).capture
  let chosen := sides eq reverse
  acceptMatched position old next (chosen.1.instantiate values) (chosen.2.instantiate values)

end OpenTuring.Equational
