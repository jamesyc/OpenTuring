module
public import OpenTuring.SetTheory.Supported.SupportAmalgam
public import OpenTuring.SetTheory.Supported.AutomorphismFamily

/-! Intersection of closed internally finite supports for every subgroup
predicate on the actual represented automorphism group. -/
@[expose] public section

namespace OpenTuring.SetTheory.Supported

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem supports_inter {order : DefinableGlobalWellOrder V} {pool books level A B : V}
    {H : V → Prop} (closed : ClosedPool order pool) (index : level ∈ pool)
    (subgroup : SubgroupPredicate (automorphisms pool books level) H)
    (aClosed : ClosedTokens pool books level A) (bClosed : ClosedTokens pool books level B)
    (aFinite : InternallyFinite A) (bFinite : InternallyFinite B)
    (aSupport : Supports (automorphisms pool books level) H A)
    (bSupport : Supports (automorphisms pool books level) H B) :
    Supports (automorphisms pool books level) H (A ∩ B) := by
  let group := automorphism_family closed index books
  intro graph member fixed
  let auto := (mem_automorphisms pool books level graph).mp member
  obtain ⟨first, second, copies⟩ := support_copies_exists closed index aClosed bClosed aFinite bFinite auto
  have firstIn : first ∈ automorphisms pool books level := (mem_automorphisms pool books level first).mpr copies.first_auto
  have secondIn : second ∈ automorphisms pool books level := (mem_automorphisms pool books level second).mpr copies.second_auto
  have firstFixed := bSupport first firstIn copies.first_fixed
  have middleSupport : Supports (automorphisms pool books level) H (image first A) :=
    aSupport.transport group subgroup
      (fun token tokenIn => (mem_tokens pool level token).mpr (aClosed.1 token tokenIn)) firstIn firstFixed
  have secondFixed := middleSupport second secondIn copies.second_fixed
  have lastSupport : Supports (automorphisms pool books level) H (image second B) :=
    bSupport.transport group subgroup
      (fun token tokenIn => (mem_tokens pool level token).mpr (bClosed.1 token tokenIn)) secondIn secondFixed
  obtain ⟨extension, extensionIn, extensionFixes, extensionAgrees⟩ :=
    copies.amalgamate closed index aClosed bClosed aFinite bFinite auto fixed
  have extensionFixed := lastSupport extension extensionIn extensionFixes
  let extensionAuto := (mem_automorphisms pool books level extension).mp extensionIn
  have factorIn : SetTheory.compose graph (reverseGraph extension) ∈ automorphisms pool books level :=
    group.compose_mem graph member _ (group.reverse_mem extension extensionIn)
  have factorFixes : Fixes (SetTheory.compose graph (reverseGraph extension)) A := by
    intro point pointIn
    obtain ⟨target, _, edge⟩ := exists_of_mem_function auto.function_on point
      ((mem_tokens pool level point).mpr (aClosed.1 point pointIn))
    exact kpair_mem_compose_iff.mpr ⟨target, edge, reverseGraph_entry.mpr
      (extensionAgrees point pointIn target edge)⟩
  have factorFixed := aSupport _ factorIn factorFixes
  have composedFixed := subgroup.compose _ factorIn factorFixed _ extensionIn extensionFixed
  have recovered : SetTheory.compose (SetTheory.compose graph (reverseGraph extension)) extension = graph := by
    rw [Permutation.compose_assoc auto.permutation extensionAuto.permutation.reverse extensionAuto.permutation,
      extensionAuto.permutation.reverse_compose, auto.permutation.compose_identity]
  exact recovered ▸ composedFixed

end OpenTuring.SetTheory.Supported
