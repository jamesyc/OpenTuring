module
import OTAxiomCheck
import OpenTuring.FirstOrder.InternalProof.CutElimination

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.ZF.Axioms
  OpenTuring.RegisterMachine.Basic

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.FirstOrder.InternalProof

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {L : Language} [L.Encodable] [L.LORDefinable] {T : Theory L} [T.Δ₁]
    {d : V} (h : Derivation T d) : ∃ bound, Ranked T bound d := Ranked.exists_bound h

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {L : Language} [L.Encodable] [L.LORDefinable] {T : Theory L} [T.Δ₁]
    {allow : V → Prop} (defined : ℒₒᵣ-predicate allow) {d : V}
    (h : Restricted T allow d) : HasHeight T allow d d := HasHeight.of_restricted defined h

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {L : Language} [L.Encodable] [L.LORDefinable] {T U : Theory L} [T.Δ₁] [U.Δ₁]
    {context : V} (formed : IsFormulaSet L context) (closed : setShift L context = context)
    (axioms : ∀ p ∈ T.Δ₁Class (V := V), neg L p ∈ context)
    (proof : Provable T (^⊥ : V)) : Derivable U context :=
  discharge_refutation formed closed axioms proof

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {L : Language} [L.Encodable] [L.LORDefinable] {s : V}
    (proof : Derivable (∅ : Theory L) s) : DerivableBelow (∅ : Theory L) 0 s :=
  cut_elimination proof

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {L : Language} [L.Encodable] [L.LORDefinable] {T : Theory L} [T.Δ₁]
    {context : V} (formed : IsFormulaSet L context) (closed : setShift L context = context)
    (axioms : ∀ p ∈ T.Δ₁Class (V := V), neg L p ∈ context)
    (proof : Provable T (^⊥ : V)) : DerivableBelow (∅ : Theory L) 0 context :=
  discharge_and_normalize formed closed axioms proof

example {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {L : Language} [L.Encodable] [L.LORDefinable] {bound height s : V}
    (proof : DerivableAt (∅ : Theory L) bound height s) :
    DerivableAt (∅ : Theory L) bound height (setShift L s) :=
  OpenTuring.FirstOrder.InternalFreeSubstitution.derivableAt_shift proof

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.FirstOrder.InternalProof.Restricted.unrestricted,
  `OpenTuring.FirstOrder.InternalProof.Ranked.exists_bound,
  `OpenTuring.FirstOrder.InternalProof.HasHeight.restricted,
  `OpenTuring.FirstOrder.InternalProof.HasHeight.of_restricted,
  `OpenTuring.FirstOrder.InternalProof.discharge_refutation,
  `OpenTuring.FirstOrder.InternalFreeSubstitution.height_substitution,
  `OpenTuring.FirstOrder.InternalProof.projection_inversion_height,
  `OpenTuring.FirstOrder.InternalProof.DerivableBelow.invert_conjunction,
  `OpenTuring.FirstOrder.InternalProof.DerivableBelow.invert_universal,
  `OpenTuring.FirstOrder.InternalProof.DerivableBelow.cut_admissible,
  `OpenTuring.FirstOrder.InternalProof.cut_elimination,
  `OpenTuring.FirstOrder.InternalProof.discharge_and_normalize]
