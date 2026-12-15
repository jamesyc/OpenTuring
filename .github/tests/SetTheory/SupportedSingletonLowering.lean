module
import OTAxiomCheck
import OpenTuring.SetTheory.Supported.SingletonLowering

set_option warningAsError true
assert_not_imported OpenTuring.Theory.NF.Axioms OpenTuring.Theory.NFU.Semantics
  OpenTuring.SetTheory.Supported.Names OpenTuring.Machine.PartialRun

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

example {order : DefinableGlobalWellOrder V}
    {pool books old level graph source fixed marker : V} (closed : ClosedPool order pool)
    (oldIndex : old ∈ pool) (index : level ∈ pool) (ordinal : IsOrdinal level)
    (proper : old ≠ 0) (above : old ∈ level) (auto : Automorphism pool books old graph)
    (sourceClosed : ClosedTokens pool books old source) (sourceFinite : InternallyFinite source)
    (marked : ∀ token ∈ source, Marked marker token)
    (fixedClosed : ClosedTokens pool books level fixed) (fixedFinite : InternallyFinite fixed)
    (sliceFixed : Fixes graph (lowerSupportSlice pool old level fixed)) :
    ∃ lifted ∈ automorphisms pool books level, Fixes lifted fixed ∧
      ∀ point ∈ source, ∀ target, (⟨point,target⟩ₖ : V) ∈ derivative pool old level lifted ↔
        (⟨point,target⟩ₖ : V) ∈ graph :=
  auto.raise_extension_agrees closed oldIndex index ordinal proper above sourceClosed sourceFinite
    marked fixedClosed fixedFinite sliceFixed

example {pool old level points : V} (above : old ∈ level) (finite : InternallyFinite points) :
    InternallyFinite (lowerSupportSlice pool old level points) := lowerSupportSlice_finite above finite

run_cmd OTAxiomCheck.check .exact OTAxiomCheck.standard [
  `OpenTuring.SetTheory.Supported.raised_closure_no_singleton_label,
  `OpenTuring.SetTheory.Supported.ClosedTokens.raise_marked,
  `OpenTuring.SetTheory.Supported.raiseGraph_defines,
  `OpenTuring.SetTheory.Supported.raiseGraph_readback,
  `OpenTuring.SetTheory.Supported.PartialIso.raise_marked,
  `OpenTuring.SetTheory.Supported.lowerSupportSlice_defines,
  `OpenTuring.SetTheory.Supported.lowerSupportSlice_finite,
  `OpenTuring.SetTheory.Supported.Automorphism.raise_fixed_cross,
  `OpenTuring.SetTheory.Supported.Automorphism.raise_adjoin_identity,
  `OpenTuring.SetTheory.Supported.Automorphism.raise_extension_agrees,
  `OpenTuring.SetTheory.Supported.singleton_support_extension]
