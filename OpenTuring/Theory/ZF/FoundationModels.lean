module
public import OpenTuring.Logic.Membership.Foundation.Semantics.ToSource
public import OpenTuring.Theory.ZF.Foundation.Models.ProofEquivalence

open OpenTuring.Logic.Membership
@[expose] public section
/-! Checked Foundation bridge, with no added consistency or soundness assumption. -/
namespace OpenTuring.Theory.ZF
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
/-- The copied source axioms also suffice for every actual Foundation ZF axiom. -/
theorem models_foundationZF_of_satisfiesZF {V:Type} [SetStructure V] [Nonempty V]
 (h:Model (fun x y:V=>x∈y)) : V↓[Language.set] ⊧* 𝗭𝗙 := by
 classical
 apply models_theory_iff.mpr
 intro φ hφ
 have ht:=OpenTuring.SetTheory.Representation.FoundationBridge.foundation_zf_axiom_translation φ hφ
 let s:Nat→V:=fun _=>Classical.choice (inferInstance:Nonempty V)
 have he:=OpenTuring.Logic.Membership.Theory.provable_valid (fun x y:V=>x∈y)
  h ht s
 have hf:=(OpenTuring.Logic.Membership.Foundation.toSource_eval (φ:Proposition Language.set) s).mpr he
 have hs:(fun i:Fin 0=>s i.val)=(![]:Fin 0→V):=Subsingleton.elim _ _
 simpa only [Semiformula.eval_emb,hs,models_iff,Semiformula.Realize,Semiformula.Evalb] using hf


theorem consistent_iff_foundation :
 Consistent ↔ FFL.Entailment.Consistent (𝗭𝗙:SetTheory) := by
 have hb : (OpenTuring.Logic.Membership.Foundation.ofSource 0 (.bot : Formula)).univCl=(⊥:SetTheorySentence) := by
  change ((⊥:SetTheorySentence):Proposition Language.set).univCl=⊥
  exact Semiformula.univCl_coe_sentence _
 rw [Consistent,FFL.Entailment.consistent_iff_unprovable_bot]
 change (¬ Provable .bot) ↔ _
 rw [OpenTuring.SetTheory.Representation.NDSemantics.zfDerivation_iff, hb]

/-- Validity in every Foundation model yields a derivation in the membership calculus. -/
theorem provable_of_valid_in_zf (p : Formula)
    (valid : ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙],
      ∀ s : Nat → V, eval (fun x y : V => x ∈ y) p s) : Provable p := by
  apply OpenTuring.SetTheory.Representation.NDSemantics.foundation_proof_to_source
  apply SetTheory.complete.{0}
  intro V _ _ _
  rw [models_iff_proposition]
  intro s
  apply (OpenTuring.Logic.Membership.Foundation.ofSource_semantics 0 ![] s p).mpr
  exact valid V _

end OpenTuring.Theory.ZF
