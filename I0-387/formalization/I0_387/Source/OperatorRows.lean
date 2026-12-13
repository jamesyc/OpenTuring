module
public import I0_387.Source.CounterMacros
import all Init.Data.Array.Set
import all Init.Data.Nat.Control
import all Init.Data.Char.Basic

/-! Bind the unbounded pairing and splitting lemmas to the local rows of
all 17 applicable concrete operator templates. Exit 63 is a continuation,
so the results apply before it is linked to an arbitrary next operator. -/
@[expose] public section
namespace I0_387.Source.CounterMacros
open OpenTuring.RegisterMachine.Observable OpenTuring.Encoding.Pairing.Cantor

def code (c : Char) : Program Nat Nat := fun pc => do
  let (_,rows) ← MacroProgram.compile c
  rows[pc]?

def pairSlots : Slots := ⟨⟨1,6,7⟩, by decide, by decide, by decide⟩
def splitSlots : Slots := ⟨⟨2,6,7⟩, by decide, by decide, by decide⟩

/-- Each entry gives the ASCII operator, the pairing start and its exit. -/
def pairSites : Array (Char × Nat × Nat) := #[
  ('0',2,0), ('1',3,1), ('2',4,2), ('3',5,3), ('4',6,4),
  ('5',7,5), ('6',8,6), ('7',9,7), ('8',10,8), ('9',11,9),
  ('a',7,5), ('b',7,5), ('c',7,5), ('i',5,0), ('m',6,1), ('u',7,2), ('e',8,3)]

def pairSite (i : Fin 17) := pairSites[i.val]!

def pairRows (c : Char) (h e : Nat) : Prop :=
  let p := code c
  p h = some (.dec 6 (h+4) (h+6)) ∧ p (h+6) = some (.inc 1 (h+5)) ∧
  p (h+5) = some (.inc 7 h) ∧ p (h+4) = some (.dec 1 e (h+2)) ∧
  p (h+2) = some (.dec 1 (h+1) (h+3)) ∧ p (h+3) = some (.inc 6 (h+2)) ∧ p (h+1) = some (.inc 7 h)

instance (c h e) : Decidable (pairRows c h e) := by unfold pairRows; infer_instance

set_option maxHeartbeats 5000000 in
theorem concrete_pair_rows : ∀ i : Fin 17, pairRows (pairSite i).1 (pairSite i).2.1 (pairSite i).2.2 := by
  decide +kernel

theorem concrete_pair (i : Fin 17) (a b c : Nat) :
    let t := pairSite i
    Moves (code t.1) pairSlots t.2.1 ⟨a,b,c⟩ t.2.2 ⟨0,0,c+pair a b⟩ := by
  let h := (pairSite i).2.1
  obtain ⟨r₀,r₁,r₂,r₃,r₄,r₅,r₆⟩ := concrete_pair_rows i
  let layout : PairLayout (code (pairSite i).1) pairSlots h (pairSite i).2.2 :=
    ⟨h+6,h+5,h+4,h+2,h+3,h+1,r₀,r₁,r₂,r₃,r₄,r₅,r₆⟩
  exact layout.run a b c

def splitSites : Array (Char × Nat) := #[('i',14), ('m',15), ('u',16), ('e',17)]
def splitSite (i : Fin 4) := splitSites[i.val]!

def splitRows (c : Char) (h : Nat) : Prop :=
  let p := code c
  p h = some (.dec 2 (h-2) (h+4)) ∧ p (h+4) = some (.inc 7 (h+3)) ∧
  p (h+3) = some (.dec 6 (h+1) h) ∧ p (h+1) = some (.dec 7 h (h+2)) ∧ p (h+2) = some (.inc 6 (h+1))

instance (c h) : Decidable (splitRows c h) := by unfold splitRows; infer_instance

set_option maxHeartbeats 1000000 in
theorem concrete_split_rows : ∀ i : Fin 4, splitRows (splitSite i).1 (splitSite i).2 := by decide +kernel

theorem concrete_split (i : Fin 4) (n b c : Nat) :
    let t := splitSite i
    let v := OpenTuring.Encoding.Pairing.Cantor.unpair (pair b c+n)
    Moves (code t.1) splitSlots t.2 ⟨n,b,c⟩ (t.2-2) ⟨0,v.1,v.2⟩ := by
  let h := (splitSite i).2
  obtain ⟨r₀,r₁,r₂,r₃,r₄⟩ := concrete_split_rows i
  let layout : SplitLayout (code (splitSite i).1) splitSlots h (h-2) :=
    ⟨h+4,h+3,h+1,h+2,r₀,r₁,r₂,r₃,r₄⟩
  exact layout.run n b c

end I0_387.Source.CounterMacros
