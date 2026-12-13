module

public import ZF171.Interpretation.NamedSemantics
public import OpenTuring.Theory.ZF.ORear.ToZF.Decode

/-! Correctness of the formula compiler on extensional membership structures. -/

@[expose] public section
namespace ZF171.HullInterpretation

open OpenTuring.ClassicalProof.Named OpenTuring.Theory.ZF.ORear

variable {V : Type u} (E : V → V → Prop)

private theorem decode_and (s : Nat → V) (p q : Nat) :
    Holds E s (cgbDec (cAnd p q)) ↔ Holds E s (cgbDec p) ∧ Holds E s (cgbDec q) := by
  classical
  simp [cAnd, cgbDec_cI, cgbDec_cF, Holds]

private theorem decode_iff (s : Nat → V) (p q : Nat) :
    Holds E s (cgbDec (cIff p q)) ↔ (Holds E s (cgbDec p) ↔ Holds E s (cgbDec q)) := by
  simp only [cIff, decode_and, cgbDec_cI, Holds]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.mp, h.mpr⟩⟩

private theorem decode_membership (s : Nat → V) (p q : Nat) :
    Holds E s (cgbDec (cMt p q)) ↔ E (s p) (s q) := by
  classical
  simp [cMt, cgbDec_cI, cgbDec_cM, cgbDec_cF, Holds]

variable (ext : ∀ x y : V, (∀ z, E z x ↔ E z y) → x = y)

include ext

theorem decode_eqMu (s : Nat → V) {u x y : Nat} (hx : x ≠ u) (hy : y ≠ u) :
    Holds E s (cgbDec (cEqMu u x y)) ↔ s x = s y := by
  simp only [cEqMu, cgbDec_cQ, Holds, decode_and, decode_iff, decode_membership,
    Function.update_self, Function.update_of_ne hx, Function.update_of_ne hy]
  constructor
  · intro h
    exact ext _ _ fun z => (h z).1
  · intro h
    simp only [h, iff_self, and_self, implies_true]

omit ext in
private theorem decode_memW_formula (w u x y : Nat) :
    cgbDec (cMemW w u x y) =
      .imp (.all w (.imp (cgbDec (cEqMu u w x)) (.imp (.mem w y) .bot))) .bot := by
  unfold cMemW
  calc
    _ = .imp (cgbDec (cQ w (cI (cEqMu u w x) (cM y w)))) (cgbDec cF) := cgbDec_cI _ _
    _ = _ := congrArg₂ FOFormula.imp
      ((cgbDec_cQ _ _).trans (congrArg (FOFormula.all w)
        ((cgbDec_cI _ _).trans (congrArg (FOFormula.imp (cgbDec (cEqMu u w x))) (cgbDec_cM y w)))))
      cgbDec_cF

omit ext in
private theorem holds_memW_formula (s : Nat → V) (q : FOFormula) (w x y : Nat)
    (hwy : y ≠ w)
    (hEq : ∀ v : V, Holds E (Function.update s w v) q ↔ v = s x) :
    Holds E s (.imp (.all w (.imp q (.imp (.mem w y) .bot))) .bot) ↔ E (s x) (s y) := by
  change (¬ ∀ v, Holds E (Function.update s w v) q →
      ¬ E ((Function.update s w v) w) ((Function.update s w v) y)) ↔ E (s x) (s y)
  simp only [hEq, Function.update_self, Function.update_of_ne hwy]
  constructor
  · intro h
    exact Classical.byContradiction (fun hn => h (fun _ he => he ▸ hn))
  · intro h hn
    exact hn (s x) rfl h

theorem decode_memW (s : Nat → V) {w u x y : Nat}
    (hwx : x ≠ w) (hwy : y ≠ w) (hux : x ≠ u) (hwu : w ≠ u) :
    Holds E s (cgbDec (cMemW w u x y)) ↔ E (s x) (s y) := by
  rw [decode_memW_formula]
  apply holds_memW_formula E s _ w x y hwy
  intro v
  exact (decode_eqMu E ext (Function.update s w v) hwu hux).trans
    (by rw [Function.update_self, Function.update_of_ne hwx])

/-- Decoding a compiled formula preserves its satisfaction for every assignment.
    Extensionality turns the compiler's membership-indiscernibility test into equality. -/
theorem holds_decode_toCGB2 (s : Nat → V) (p : FOFormula) :
    Holds E s (cgbDec (toCGB2 p)) ↔ Holds E s p := by
  induction p generalizing s with
  | bot => simp [toCGB2, cgbDec_cF]
  | eq x y =>
    change Holds E s (cgbDec (cEqMu (max x y + 1) x y)) ↔ s x = s y
    exact decode_eqMu E ext s (by omega) (by omega)
  | mem x y =>
    change Holds E s (cgbDec (cMemW (max x y + 1) (max x y + 2) x y)) ↔ E (s x) (s y)
    exact decode_memW E ext s (by omega) (by omega) (by omega) (by omega)
  | imp p q ip iq => simp only [toCGB2, cgbDec_cI, Holds, ip, iq]
  | all i p ih => simp only [toCGB2, cgbDec_cQ, Holds, ih]

end ZF171.HullInterpretation
