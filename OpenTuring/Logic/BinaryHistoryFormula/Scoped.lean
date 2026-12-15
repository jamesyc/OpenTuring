module
public import OpenTuring.Logic.BinaryHistoryFormula.Syntax
public import OpenTuring.Machine.Binary.StateEncoding
public import OpenTuring.Logic.Membership.ScopedFormula

/-! Checked configuration and history binders. The transition receives six
bounded coordinates at the same binder depth. The raw representation is used for the
existing membership semantics and historical sentence identities. -/
@[expose] public section
namespace OpenTuring.Logic.Membership
open OpenTuring.Logic.FirstOrder.Internal (Configuration)
open OpenTuring.Machine.Binary

abbrev Coordinates (d : Nat) := Configuration (Level d)

namespace Coordinates
open UncheckedSetFormula

def ofLevels (c : Levels) (h : inScope d c) : Configuration (Level d) :=
  ⟨⟨c.state, h.1⟩, ⟨c.left, h.2.1⟩, ⟨c.right, h.2.2⟩⟩

def raw (c : Coordinates d) : Levels := ⟨c.state.val, c.left.val, c.right.val⟩

theorem scope (c : Coordinates d) : inScope d (raw c) :=
  ⟨c.state.isLt, c.left.isLt, c.right.isLt⟩

end Coordinates

def Level.under (x : Level d) (n : Nat) : Level (d + n) :=
  ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.le_add_right _ _)⟩

def Coordinates.under (c : Coordinates d) (n : Nat) : Coordinates (d + n) :=
  ⟨c.state.under n, c.left.under n, c.right.under n⟩

/-- A row encoding works at every surrounding binder depth. -/
abbrev HistoryEdge := ∀ {d : Nat}, Coordinates d → Coordinates d → ScopedFormula d

namespace HistoryEdge
open UncheckedSetFormula

/-- Preserve the original flat syntax for historical formula identities. -/
def flatUnary {Q : Type v} (labels : StateEncoding Q) (table : Transition Q) : HistoryEdge :=
  fun s t => ⟨binaryStep labels.states labels.code table s.raw t.raw _,
    scope_binaryStep _ _ _ s.scope t.scope⟩

/-- Flat checked edges for arbitrary, possibly sparse, state encodings. -/
def flat {Q : Type v} (labels : StateEncoding Q) (table : Transition Q) : HistoryEdge :=
  fun s t => ⟨binaryStepCompact labels.states labels.code table s.raw t.raw _,
    scope_binaryStepCompact _ _ _ s.scope t.scope⟩

end HistoryEdge

/-- Recover the original coordinate test when exact unary syntax matters. -/
def ScopedFormula.numeralUnary (n : Nat) (x : Level d) : ScopedFormula d :=
  ⟨UncheckedSetFormula.numeral n x.val d, UncheckedSetFormula.scope_numeral n x.isLt⟩

/-- Typed numerals use guarded doubling by default. -/
def ScopedFormula.numeral (n : Nat) (x : Level d) : ScopedFormula d :=
  ScopedFormula.compactNumeral n x

namespace ScopedFormula

def natObject (x : Level d) : ScopedFormula d :=
  ⟨UncheckedSetFormula.natObject x.val d,
    UncheckedSetFormula.scope_natObject x.isLt⟩

def empty (x : Level d) : ScopedFormula d :=
  ⟨UncheckedSetFormula.empty x.val d,
    UncheckedSetFormula.scope_empty x.isLt⟩

def successor (x y : Level d) : ScopedFormula d :=
  ⟨UncheckedSetFormula.successor x.val y.val d,
    UncheckedSetFormula.scope_successor x.isLt y.isLt⟩

def functionOn (f x : Level d) : ScopedFormula d :=
  ⟨UncheckedSetFormula.functionOn f.val x.val d,
    UncheckedSetFormula.scope_functionOn f.isLt x.isLt⟩

def graphValue (f x y : Level d) : ScopedFormula d :=
  ⟨UncheckedSetFormula.graphValue f.val x.val y.val d,
    UncheckedSetFormula.scope_graphValue f.isLt x.isLt y.isLt⟩

def move (read write right : Bool) (next : Nat) (s t : Coordinates d) : ScopedFormula d :=
  ⟨UncheckedSetFormula.moveCompact read write right next s.raw t.raw d,
    UncheckedSetFormula.scope_moveCompact _ _ _ _ s.scope t.scope⟩

def successfulRow (source : Nat) (read write right : Bool) (next : Nat)
    (s t : Coordinates d) : ScopedFormula d :=
  both (numeral source s.state) (move read write right next s t)

def allOf : List (ScopedFormula d) → ScopedFormula d
  | [] => neg falsity
  | p :: ps => both p (allOf ps)

def someConfig (body : Coordinates (d+3) → ScopedFormula (d+3)) : ScopedFormula d :=
  someSet fun q => someSet fun l => someSet fun r => body ⟨q.under 2, l.weaken, r⟩

def atConfiguration (graphs : Coordinates d) (time : Level d)
    (body : Coordinates (d+3) → ScopedFormula (d+3)) : ScopedFormula d :=
  someConfig fun c =>
    let g := graphs.under 3
    let i := time.under 3
    allOf [graphValue g.state i c.state, graphValue g.left i c.left,
      graphValue g.right i c.right, body c]

/-- Internal time ranges over the model's own natural numbers. -/
def history (edge : HistoryEdge)
    (initial : ∀ {d}, Level d → Coordinates d → ScopedFormula d)
    (terminal : ∀ {d}, Coordinates d → ScopedFormula d) : Sentence :=
  someSet fun k => someSet fun dom => someSet fun z => someConfig fun graphs =>
    let k := k.under 5
    let dom := dom.under 4
    let z := z.under 3
    allOf [natObject k, successor k dom, empty z,
      functionOn graphs.state dom, functionOn graphs.left dom, functionOn graphs.right dom,
      atConfiguration graphs z (initial (z.under 3)),
      eachIn k fun i => someSet fun j => both (successor i.weaken j)
        (atConfiguration (graphs.under 2) i.weaken fun s =>
          atConfiguration (graphs.under 5) (j.under 3) fun t => edge (s.under 3) t),
      atConfiguration graphs k terminal]

end ScopedFormula
end OpenTuring.Logic.Membership
