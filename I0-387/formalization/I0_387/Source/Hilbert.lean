module
public import I0_387.Source.NativeRules
public import OpenTuring.Calculus.SevenHead.Generic.Logic

/-! The logical fragment of the emitted AX rule with native equality. -/
@[expose] public section
namespace I0_387Native.NativeHilbert.Rules
open OpenTuring.Calculus.SevenHead.Generic I0_387.Source I0_387Native.NativeRules
open OpenTuring.Calculus.SevenHead
variable {X : Type}

variable {codes : Codes X} (rules : Rules codes)

def implicationRules : RestrictedImplication.Rules codes.imp (fun _ _ => True) (fun p => PLift (rules.Prov p)) :=
  RestrictedImplication.ofSingle _ rules.implies fun a b c d => rules.head
    (a := c) (b := d) (c := a) (x := b) (by simp [AX.heads, constructors])

def hilbert : Logic X :=
  let L : CommutingLogic X := {
    toCodes := codes
    Prov := rules.Prov
    mp := rules.implies
    gen := rules.generalize
    k := fun a b => (RestrictedImplication.k (implicationRules rules) a b).down
    s := fun a b c => (RestrictedImplication.s (implicationRules rules) a b c).down
    peirce := fun a b => (RestrictedImplication.peirce (implicationRules rules) a b).down
    r2 a b c := rules.head (a := a) (b := b) (c := c) (x := codes.bot) (by simp [AX.heads, constructors, AX.ex, AX.neg])
    h1 a b := rules.head (a := a) (b := b) (c := codes.bot) (x := codes.bot)
      (by simp [AX.heads, constructors, AX.ex, AX.neg, Codes.ex, Codes.neg, Codes.head1])
    h2 a b c := rules.head (a := a) (b := b) (c := c) (x := codes.bot)
      (by simp [AX.heads, constructors, AX.ex, AX.neg, Codes.head2]) }
  ⟨L.toModalRules, L.toLogic.universalVacuity⟩

local notation "L" => rules.hilbert
local infixr:55 " ⟹ " => codes.imp

theorem eq_witness (x y : X) : (L).Prov ((L).ex x ((L).eq x y)) :=
  rules.head (a := x) (b := y) (c := codes.bot) (x := codes.bot) (by simp [AX.heads, constructors, AX.ex, AX.neg, Codes.ex, Codes.neg, hilbert])

theorem eq_join (c a b : X) : (L).Prov ((L).eq c a ⟹ ((L).eq c b ⟹ (L).eq a b)) :=
  rules.head (a := a) (b := b) (c := c) (x := codes.bot) (by simp [AX.heads, constructors, AX.ex, AX.neg, Codes.ex, Codes.neg, hilbert])

theorem vac_eq {a b c : X} (ha : c ≠ a) (hb : c ≠ b) : (L).Prov ((L).eq a b ⟹ (L).all c ((L).eq a b)) := by
  have fields : (L).Ctx [] (AX.oldBundle (constructors codes) (AX.factors (constructors codes) a b c)) := .thm (rules.bundle ha hb)
  exact fields.andRight.andRight.andLeft.andRight.empty

theorem vac_mem {a b c : X} (ha : c ≠ a) (hb : c ≠ b) : (L).Prov ((L).mem a b ⟹ (L).all c ((L).mem a b)) := by
  have fields : (L).Ctx [] (AX.oldBundle (constructors codes) (AX.factors (constructors codes) a b c)) := .thm (rules.bundle ha hb)
  exact fields.andRight.andRight.andLeft.andLeft.empty

theorem eq_refl (x y : X) (distinct : y ≠ x) : (L).Prov ((L).eq x x) := by
  let a := (L).eq y x
  let b := (L).eq x x
  have twice : (L).Ctx [a] b := .mp .head (.mp .head (.thm (rules.eq_join y x x)))
  have proof : (L).Prov (a ⟹ b) := twice.deduction.empty
  exact (Logic.Ctx.existsElim y (rules.vac_eq distinct distinct) (.thm ((L).gen _ proof))
    (.thm (rules.eq_witness _ _))).empty

theorem eq_symm (fresh : ∀ a : X, ∃ b, b ≠ a) (a b : X) : (L).Prov ((L).eq a b ⟹ (L).eq b a) := by
  obtain ⟨c, distinct⟩ := fresh a
  exact (L).mp (rules.eq_refl a c distinct) ((L).mp (rules.eq_join a b a) ((L).exchange _ _ _))

theorem eq_trans (fresh : ∀ a : X, ∃ b, b ≠ a) (a b c : X) :
    (L).Prov ((L).eq a b ⟹ ((L).eq b c ⟹ (L).eq a c)) := by
  have symmetry : (L).Ctx [(L).eq a b] ((L).eq b a) := .mp .head (.thm (rules.eq_symm fresh a b))
  exact (.mp symmetry (.thm (rules.eq_join b a c)) : (L).Ctx [(L).eq a b] _).deduction.empty

theorem mem_left (a b w : X) : (L).Prov ((L).eq a b ⟹ ((L).mem a w ⟹ (L).mem b w)) :=
  rules.head (a := b) (b := w) (c := a) (x := codes.bot) (by simp [AX.heads, constructors, hilbert])

theorem mem_right (a b w : X) : (L).Prov ((L).eq a b ⟹ ((L).mem w a ⟹ (L).mem w b)) :=
  rules.head (a := a) (b := b) (c := w) (x := codes.bot) (by simp [AX.heads, constructors, hilbert])

def eqLogic (fresh : ∀ a : X, ∃ b, b ≠ a) (admissible : X → Prop) : EqLogic X where
  toLogic := rules.hilbert
  E := codes.eq
  ok := admissible
  witness x y _ _ _ := (L).mp (rules.eq_witness x y) ((L).existsMono x (rules.eq_symm fresh x y))
  eVac _ _ _ ca cb _ _ _ := rules.vac_eq ca cb
  memVac _ _ _ ca cb := rules.vac_mem ca cb
  eSymm a b _ _ := rules.eq_symm fresh a b
  eTrans a b c _ _ _ := rules.eq_trans fresh a b c

end I0_387Native.NativeHilbert.Rules
