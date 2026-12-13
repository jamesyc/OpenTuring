module
public import OpenTuring.Rewriting.Encoded.Contexts
@[expose] public section

open OpenTuring.Rewriting
open OpenTuring.Encoding.Words

namespace OpenTuring.Rewriting.Encoded.ForestPrefix

/-- A decoder fragment checks either a single symbol header or one whole term. -/
inductive Field where
  | head (arity tag : Nat)
  | tree (t : RawTerm)

def word : List Field → List Token
  | [] => []
  | .head a k :: rest => ⟨a,k⟩ :: word rest
  | .tree t :: rest => t.tokens ++ word rest

def rebuild : List Field → List RawTerm → List RawTerm
  | [], rest => rest
  | .tree t :: fs, rest => t :: rebuild fs rest
  | .head a k :: fs, rest =>
    let xs := rebuild fs rest
    .app k (xs.take a) :: xs.drop a

/-- Number of pending children while reading the Polish word. -/
inductive Layout : Nat → List Field → Nat → Prop where
  | done : Layout n [] n
  | head : Layout (n+a) fs m → Layout (n+1) (.head a k :: fs) m
  | tree : Layout n fs m → Layout (n+1) (.tree t :: fs) m

/-- If a prefix matches a well-formed forest, every omitted final subtree
comes from that forest. The ambient words after the forest can be arbitrary. -/
theorem recover {n fs m} (shape : Layout n fs m) (forest : List RawTerm)
    (outside tail : List Token) (arity : forest.length = n)
    (hit : forest.flatMap RawTerm.tokens ++ outside = word fs ++ tail) :
    ∃ rest : List RawTerm, rest.length = m ∧ rebuild fs rest = forest ∧
      tail = rest.flatMap RawTerm.tokens ++ outside := by
  induction shape generalizing forest outside tail with
  | done => exact ⟨forest, arity, rfl, hit.symm⟩
  | @head n a fs m k _ ih =>
    cases forest with
    | nil => simp at arity
    | cons t ts =>
      obtain ⟨tag, children⟩ := t
      simp only [List.flatMap_cons, RawTerm.tokens_app, List.cons_append, List.append_assoc,
        word, List.cons.injEq] at hit
      obtain ⟨hdr, hit⟩ := hit
      cases hdr
      have length : (children ++ ts).length = n + children.length := by
        simp only [List.length_cons] at arity
        simp only [List.length_append]
        omega
      obtain ⟨rest, hlen, reconstruction, suffix⟩ :=
        ih (children ++ ts) outside tail length (by simpa [List.append_assoc] using hit)
      exact ⟨rest, hlen, by simp [rebuild, reconstruction], suffix⟩
  | @tree n fs m t _ ih =>
    cases forest with
    | nil => simp at arity
    | cons x xs =>
      simp only [List.flatMap_cons, word, List.append_assoc] at hit
      obtain ⟨rfl, suffix⟩ := RawTerm.prefix_unique hit
      have length : xs.length = n := by simpa using arity
      obtain ⟨rest, hlen, reconstruction, wordEq⟩ := ih xs outside tail length suffix
      exact ⟨rest, hlen, by simp [rebuild, reconstruction], wordEq⟩

end OpenTuring.Rewriting.Encoded.ForestPrefix
