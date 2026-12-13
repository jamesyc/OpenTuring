module
public import I3_276.Calibration.LexicalLayout
public import I3_276.Search.Layout
public import I3_276.Search.ModelProgram
@[expose] public section

open OpenTuring

namespace I3_276.Lexical
open OpenTuring.Compiler
open Search (Code Stmt Layout reg)

/-- An ordinary block can be placed in any lexical context with the given
normal return address. This is the interface needed at a loop or branch. -/
def Block (c : Code) (p : (Program (Fin 12))) (i j : Nat) : Prop :=
  ∀ k : Cont, k .normal = j → Placed c p i k

theorem Block.seq {c i j t p q} (a : Block c p i j) (b : Block c q j t) :
    Block c (.seq p q) i t :=
  fun k e => .seq (a (left k j) rfl) (b (right k i) e)

/-- The two source languages describe the same contiguous code segment. -/
def Lowers (s : Stmt) (p : (Program (Fin 12))) : Prop :=
  ∀ {c i j}, Layout c s i j → Block c p i j

theorem splitCons {c a xs i j} (h : Layout c (.seq (a::xs)) i j) :
    ∃ m, Layout c a i m ∧ Layout c (.seq xs) m j := by
  cases h with | cons p ps => exact ⟨_,p,ps⟩

theorem empty_eq {c i j} (h : Layout c (.seq []) i j) : i = j := by cases h; rfl

theorem single_eq {c i j a} (h : Layout c (.seq [a]) i j) : Layout c a i j := by
  obtain ⟨m,h,q⟩ := splitCons h
  exact empty_eq q ▸ h

theorem splitBranch {c r p q i k} (h : Layout c (.branch r p q) i k) :
    ∃ a b, c.row i = some (.decNZ r b a) ∧ Layout c p a k ∧ Layout c q b k := by
  cases h with | branch _ row hp hq => exact ⟨_,_,row,hp,hq⟩

theorem go_eq {c l i j} (h : Layout c (.go l) i j) : i = Search.labelPC l := by cases h; rfl

namespace Lowers

theorem nil : Lowers (.seq []) (Source.break_ 0) := by
  intro c i j h k e
  exact .escape ((empty_eq h).trans e.symm)

theorem inc (r : Nat) : Lowers (.inc r) (Source.inc (reg r)) := by
  intro c i j h k e
  cases h with
  | inc hr row =>
    apply Placed.inc
    simpa [reg,Nat.mod_eq_of_lt hr,e] using row

theorem single {p a} (h : Lowers p a) : Lowers (.seq [p]) a :=
  fun place => h (single_eq place)

theorem cons {p ps a b} (hp : Lowers p a) (ht : Lowers (.seq ps) b) :
    Lowers (.seq (p::ps)) (.seq a b) := by
  intro c i j h
  obtain ⟨m,left,right⟩ := splitCons h
  exact (hp left).seq (ht right)

theorem pair {p q a b} (hp : Lowers p a) (hq : Lowers q b) :
    Lowers (.seq [p,q]) (.seq a b) := cons hp (single hq)

theorem ifZeroElseDecrement {r p a} (hp : Lowers p a) :
    Lowers (.branch r (.seq []) p) (Source.ifZeroElseDecrement (reg r) a) := by
  intro c i j h k eq
  cases h with
  | branch hr row no yes =>
    obtain rfl := empty_eq no
    apply Placed.seq _ (hp yes _ eq)
    apply Placed.seq _ (.escape eq.symm)
    apply Placed.dec
    simpa [left,Flow.fromLeft,reg,Nat.mod_eq_of_lt hr] using row

theorem decrementIfPositive {r p a} (hp : Lowers p a) :
    Lowers (.branch r p (.seq [])) (Source.decrementIfPositive (reg r) a) := by
  intro c i j h k eq
  cases h with
  | branch hr row yes no =>
    obtain rfl := empty_eq no
    apply Placed.seq _ (hp yes _ eq)
    apply Placed.dec
    simpa [left,Flow.fromLeft,reg,Nat.mod_eq_of_lt hr,eq] using row

theorem branch {r p q a b} (hp : Lowers p a) (hq : Lowers q b) :
    Lowers (.branch r p q) (ModelSearch.branch (reg r) a b) := by
  intro c i j h k eq
  cases h with
  | branch hr row yes no =>
    refine Placed.seq (Placed.seq (Placed.dec ?_) (.seq (hp yes _ rfl) (.escape ?_))) (hq no _ eq)
    · simpa [left,Flow.fromLeft,reg,Nat.mod_eq_of_lt hr] using row
    · exact eq.symm

theorem whileBlock {c i a j p r} (valid : r < 12) (row : c.row i = some (.decNZ r j a))
    (body : Block c p a i) : Block c (Source.whileDecrementing (reg r) p) i j := by
  intro k e
  apply Placed.seq _ (.seq (body _ rfl) (.repeatAt rfl))
  apply Placed.dec
  simpa [left,right,Flow.fromLeft,Flow.fromRight,reg,Nat.mod_eq_of_lt valid,e] using row

theorem loop {r p a} (hp : Lowers p a) :
    Lowers (.loop r false p) (Source.whileDecrementing (reg r) a) := by
  intro c i j h
  cases h with
  | loop valid row body => exact whileBlock valid row (hp body)

theorem post {r p a} (hp : Lowers p a) :
    Lowers (.loop r true p) (.seq a (Source.whileDecrementing (reg r) a)) := by
  intro c i j h
  cases h with
  | loop valid row body => exact (hp body).seq (whileBlock valid row (hp body))

theorem clear (r : Nat) : Lowers (Search.clear r) (Source.clear (reg r)) := by
  intro c i j h k e
  cases h with
  | loop valid row body =>
    obtain rfl := empty_eq body
    apply Placed.seq _ (.repeatAt rfl)
    apply Placed.dec
    simpa [left,right,Flow.fromLeft,Flow.fromRight,reg,Nat.mod_eq_of_lt valid,e] using row

end Lowers
end I3_276.Lexical
