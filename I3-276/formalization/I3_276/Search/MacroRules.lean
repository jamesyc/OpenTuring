module
public import I3_276.Search.Semantics
public import Mathlib.Data.List.Forall2
public import OpenTuring.Calculus.GuardedEquations.Search.SearchProgram
@[expose] public section

namespace I3_276.Search

open OpenTuring.Compiler OpenTuring.Equational OpenTuring.Encoding.Words

/-- Rules common to execution and placement of the scheduler's ordinary macros. -/
structure MacroRules (Matches : Stmt → (Program (Fin 12)) → Prop) : Prop where
  inc : ∀ r, Matches (.inc r) (Source.inc (reg r))
  clear : ∀ r, Matches (Search.clear r) (Source.clear (reg r))
  single : ∀ {p q}, Matches p q → Matches (.seq [p]) q
  cons : ∀ {p ps a b}, Matches p a → Matches (.seq ps) b → Matches (.seq (p :: ps)) (.seq a b)
  empty : Matches (.seq []) (Source.break_ 0)
  loop : ∀ {r p a}, Matches p a → Matches (.loop r false p) (Source.whileDecrementing (reg r) a)
  ifZeroElseDecrement : ∀ {r p a}, Matches p a → Matches (.branch r (.seq []) p) (Source.ifZeroElseDecrement (reg r) a)
  decrementIfPositive : ∀ {r p a}, Matches p a → Matches (.branch r p (.seq [])) (Source.decrementIfPositive (reg r) a)

namespace MacroRules

variable {Matches : Stmt → (Program (Fin 12)) → Prop} (rules : MacroRules Matches)
include rules

theorem pair {p q a b} (hp : Matches p a) (hq : Matches q b) :
    Matches (.seq [p,q]) (.seq a b) :=
  rules.cons hp (rules.single hq)

omit rules in
theorem copies {p q} (n : Nat) (h : Matches p q) :
    List.Forall₂ Matches (List.replicate n p) (List.replicate n q) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons h ih

/-- Convert a list of ordinary fragments, preserving the right-associated lexical block. -/
theorem block {ps qs} (h : List.Forall₂ Matches ps qs) : Matches (.seq ps) (Source.block qs) := by
  induction h with
  | nil => exact rules.empty
  | cons hp ht ih => cases ht with
    | nil => exact rules.single hp
    | cons => exact rules.cons hp ih

theorem move (r t : Nat) : Matches (Search.move r t) (Source.move (reg r) (reg t)) :=
  rules.loop (rules.single (rules.inc t))

theorem unpair (a b r : Nat) :
    Matches (Search.unpair a b r) (Source.unpair (reg a) (reg b) (reg r)) :=
  rules.loop (rules.pair (rules.inc b) (rules.ifZeroElseDecrement (rules.move b a)))

theorem copy (r a : Nat) : Matches (Search.copy r a) (SearchProgram.copy (reg r) (reg a)) :=
  rules.pair (rules.loop (rules.pair (rules.inc a) (rules.inc Search.u))) (rules.move Search.u r)

theorem pop (r a : Nat) : Matches (Search.pop r a) (SearchProgram.pop (reg r) (reg a)) :=
  rules.pair (rules.unpair a Search.u r) (rules.move Search.u r)

theorem read (r : Nat) : Matches (Search.read r) (SearchProgram.read (reg r)) :=
  rules.pair (rules.pop Search.pl Search.tok) (rules.move Search.tok r)

theorem compare : Matches Search.compareFields SearchProgram.compare :=
  rules.pair (rules.loop (rules.single (rules.ifZeroElseDecrement (rules.clear Search.guess))))
    (rules.decrementIfPositive (rules.pair (rules.clear Search.expct) (rules.clear Search.guess)))

theorem eat : Matches Search.eat SearchProgram.eat := rules.pair (rules.pop Search.fr Search.tok) rules.compare

theorem exchange : Matches Search.exchange SearchProgram.exchange :=
  rules.cons (rules.move Search.fr Search.u) (rules.pair (rules.move Search.lv Search.fr) (rules.move Search.u Search.lv))

theorem dictionaryPart (b : Bool) : Matches (Search.dictionaryPart b) (SearchProgram.dictionaryPart b) := by
  cases b <;> exact rules.cons (rules.unpair Search.expct Search.u Search.tmp) (rules.pair (rules.move _ Search.tmp) (rules.clear _))

theorem literal (t : OpenTuring.Encoding.Words.Token) :
    Matches (Search.emit (.literal t)) (SearchProgram.literalToken t) := by
  apply rules.block
  exact List.rel_append (List.rel_append (List.rel_append (copies _ (rules.inc Search.expct)) (.cons rules.eat .nil))
    (copies _ (rules.inc Search.expct))) (.cons rules.eat .nil)

theorem scanBody (s : Fin 4) : Matches (Search.scanBody s) (SearchProgram.scanBody s) := by
  apply rules.block
  exact List.rel_append (List.rel_append (.cons (rules.pop Search.tmp Search.expct) (.cons (rules.copy Search.expct Search.goal)
    (.cons (rules.inc Search.expct) (.cons rules.eat (.cons (rules.pop Search.tmp Search.expct) .nil)))))
    (copies _ (rules.inc Search.expct))) (.cons rules.eat .nil)

theorem restart : Matches Search.restartFragment SearchProgram.restart := by
  apply rules.block
  exact List.rel_append (.cons (rules.copy Search.np Search.pl) (.cons (rules.inc Search.np)
    (.cons (rules.clear Search.fr) .nil))) (copies 4 (rules.inc Search.fr))

theorem produce : Matches Search.produceFragment SearchProgram.produce :=
  rules.pair (rules.pop Search.pl Search.tok) (rules.loop (rules.pair (rules.inc Search.guess) (rules.inc Search.lv)))

theorem field : Matches Search.fieldFragment SearchProgram.contextField :=
  rules.pair (rules.pop Search.lv Search.expct) rules.eat

theorem output_list :
    List.Forall₂ Matches [Search.clear Search.goal, Search.move Search.fr Search.expct,
      Search.move Search.lv Search.tok, Search.compareFields, Search.clear Search.dc]
      SearchProgram.output :=
  .cons (rules.clear Search.goal) (.cons (rules.move Search.fr Search.expct) (.cons (rules.move Search.lv Search.tok)
    (.cons rules.compare (.cons (rules.clear Search.dc) .nil))))

end MacroRules
end I3_276.Search
