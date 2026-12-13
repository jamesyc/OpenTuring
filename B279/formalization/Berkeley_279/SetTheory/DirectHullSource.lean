module
public import OpenTuring.SetTheory.GateModel.DirectZF
public import Berkeley_279.SetTheory.PrimitiveSemantics

/-!
# Connecting the emitted matrices to the direct hull theorem

All three finite assumptions are connected to the *actual* emitted primitive
axioms.  The first axiom concerns the separate native `E` relation.  Its use
below explicitly requires that `E` detect actual inequality; no native-model
extraction theorem establishing that premise is asserted here.
-/

@[expose] public section
namespace Berkeley_279.SetTheory.DirectHull
open OpenTuring.GateModel.Direct
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Berkeley_279.Source
open OpenTuring.GateModel

variable {V : Type*} [SetStructure V]

/-- The literal first axiom gives ordinary Extensionality when the native
relation detects inequality.  That model-interface premise is explicit. -/
theorem extensionality_of_emitted (nativeE : V → V → Prop)
    (detects_inequality : ∀ x y, x ≠ y → nativeE x y)
    (h1 : ∀ s, axiom1.eval (fun x y : V => x ∈ y) nativeE s) :
    ∀ x y : V, (∀ z, z ∈ x ↔ z ∈ y) → x = y := by
  intro x y hxy
  let s : Nat → V := fun i => if i = 0 then y else x
  have h := (eval_axiom1 _ nativeE s).mp (h1 s)
  have hE : ¬nativeE x y := by
    apply h
    simpa [s] using hxy
  exact Classical.byContradiction (fun hn => hE (detects_inequality x y hn))

/-- Every instance of the literal Foundation matrix supplies ordinary
Foundation, including the original free witness variable. -/
theorem foundation_of_emitted (nativeE : V → V → Prop)
    (h2 : ∀ s, axiom2.eval (fun x y : V => x ∈ y) nativeE s) :
    OpenTuring.GateModel.Direct.Foundation (fun x y : V => x ∈ y) := by
  apply (openFoundation_iff_foundation _).mp
  intro A w hw
  let s : Nat → V := fun i => if i = 0 then A else w
  have h := (eval_axiom2 _ nativeE s).mp (h2 s)
  simpa [s] using h hw

/-- Every instance of the literal intersection matrix supplies the exact
binary-intersection operation needed by the hull Separation construction. -/
theorem intersection_of_emitted (nativeE : V → V → Prop)
    (h3 : ∀ s, axiom3.eval (fun x y : V => x ∈ y) nativeE s) :
    OpenTuring.GateModel.Direct.BinaryIntersection (fun x y : V => x ∈ y) := by
  intro A B
  let s : Nat → V := fun i => if i = 0 then A else B
  simpa [s] using (eval_axiom3 _ nativeE s).mp (h3 s)

/-- This closes the literal Foundation/intersection-to-ZF portion.  The
remaining premises are the shared definable hull principle and ordinary
Extensionality; neither is concealed in an assumption of ZF. -/
theorem models_ZF_of_emitted [Nonempty V] [GateHull V]
    (nativeE : V → V → Prop)
    (ext : ∀ x y : V, (∀ z, z ∈ x ↔ z ∈ y) → x = y)
    (h2 : ∀ s, axiom2.eval (fun x y : V => x ∈ y) nativeE s)
    (h3 : ∀ s, axiom3.eval (fun x y : V => x ∈ y) nativeE s) :
    V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
  models_ZF ⟨ext, foundation_of_emitted nativeE h2, intersection_of_emitted nativeE h3⟩

/-- Full ZF in the original structure from all three literal matrices, the
shared definable hull principle, and the explicitly stated native-E interface.
This does not assume ZF or identify native `E` with inequality by definition. -/
theorem models_ZF_of_three_emitted [Nonempty V] [GateHull V]
    (nativeE : V → V → Prop)
    (detects_inequality : ∀ x y, x ≠ y → nativeE x y)
    (h1 : ∀ s, axiom1.eval (fun x y : V => x ∈ y) nativeE s)
    (h2 : ∀ s, axiom2.eval (fun x y : V => x ∈ y) nativeE s)
    (h3 : ∀ s, axiom3.eval (fun x y : V => x ∈ y) nativeE s) :
    V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 :=
  models_ZF_of_emitted nativeE
    (extensionality_of_emitted nativeE detects_inequality h1) h2 h3

end Berkeley_279.SetTheory.DirectHull
