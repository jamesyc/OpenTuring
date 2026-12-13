module
public import OpenTuring.Rewriting.Encoded.ForestPrefix
@[expose] public section

open OpenTuring

open OpenTuring.Rewriting

namespace I3_276.Calculus.SharedSuffix

open OpenTuring.Rewriting.Encoded.ForestPrefix

def conv (a : RawTerm) : RawTerm := .app 4 [a]
def nand (a b : RawTerm) : RawTerm := .app 3 [a,b]
def prod (a b : RawTerm) : RawTerm := .app 4 [a,b]

def converseLeft (a : RawTerm) : List Field := [.head 2 3, .head 1 4, .tree a, .head 1 4]
def converseRight (a : RawTerm) : List Field := [.head 1 4, .head 2 3, .tree a]
def assocLeft (a : RawTerm) : List Field := [.head 2 4, .tree a, .head 2 4]
def assocRight (a : RawTerm) : List Field := [.head 2 4, .head 2 4, .tree a]

private theorem one {fs} (shape : Layout 1 fs 1) {source : RawTerm} {outside tail}
    (hit : source.tokens ++ outside = word fs ++ tail) :
    ∃ b : RawTerm, rebuild fs [b] = [source] ∧ tail = b.tokens ++ outside := by
  obtain ⟨rest, length, rec, suf⟩ := recover shape [source] outside tail rfl (by simpa using hit)
  match rest with
  | [b] => exact ⟨b, rec, by simpa using suf⟩
  | [] | _ :: _ :: _ => simp at length

private theorem two {fs} (shape : Layout 1 fs 2) {source : RawTerm} {outside tail}
    (hit : source.tokens ++ outside = word fs ++ tail) :
    ∃ b c : RawTerm, rebuild fs [b,c] = [source] ∧ tail = b.tokens ++ c.tokens ++ outside := by
  obtain ⟨rest, length, rec, suf⟩ := recover shape [source] outside tail rfl (by simpa using hit)
  match rest with
  | [b,c] => exact ⟨b, c, rec, by simpa using suf⟩
  | [] | [_] | _ :: _ :: _ :: _ => simp at length

theorem recover_converse_left {a s : RawTerm} {outside tail}
    (hit : s.tokens ++ outside = word (converseLeft a) ++ tail) :
    ∃ b, s = nand (conv a) (conv b) ∧ tail = b.tokens ++ outside := by
  have shape : Layout 1 (converseLeft a) 1 := .head (.head (.tree (.head .done)))
  obtain ⟨b, rec, suffix⟩ := one shape hit
  exact ⟨b, (List.cons.inj rec).1.symm, suffix⟩

theorem recover_converse_right {a s : RawTerm} {outside tail}
    (hit : s.tokens ++ outside = word (converseRight a) ++ tail) :
    ∃ b, s = conv (nand a b) ∧ tail = b.tokens ++ outside := by
  have shape : Layout 1 (converseRight a) 1 := .head (.head (.tree .done))
  obtain ⟨b, rec, suffix⟩ := one shape hit
  exact ⟨b, (List.cons.inj rec).1.symm, suffix⟩

theorem recover_assoc_left {a s : RawTerm} {outside tail}
    (hit : s.tokens ++ outside = word (assocLeft a) ++ tail) :
    ∃ b c, s = prod a (prod b c) ∧ tail = b.tokens ++ c.tokens ++ outside := by
  have shape : Layout 1 (assocLeft a) 2 := .head (.tree (.head .done))
  obtain ⟨b,c,rec,suffix⟩ := two shape hit
  exact ⟨b,c,(List.cons.inj rec).1.symm,suffix⟩

theorem recover_assoc_right {a s : RawTerm} {outside tail}
    (hit : s.tokens ++ outside = word (assocRight a) ++ tail) :
    ∃ b c, s = prod (prod a b) c ∧ tail = b.tokens ++ c.tokens ++ outside := by
  have shape : Layout 1 (assocRight a) 2 := .head (.head (.tree .done))
  obtain ⟨b,c,rec,suffix⟩ := two shape hit
  exact ⟨b,c,(List.cons.inj rec).1.symm,suffix⟩

end I3_276.Calculus.SharedSuffix
