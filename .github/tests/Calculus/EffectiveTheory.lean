module
public import OpenTuring.Calculus.SevenHead.Internal.Tait.EffectiveTheory

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic
open OpenTuring.Internal OpenTuring.Internal.Tait

example {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] (L : IntLogic V) :
    Provable (effectiveTheory L.D) (^⊥ : V) ↔ L.Pr 1 :=
  L.effective_refutation_iff

example {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (L : IntLogic V (FFL.FirstOrder.Semiformula ℒₒᵣ V 1)) [L.Sigma1Presentation] :
    Provable L.effectiveTheory (^⊥ : V) ↔ L.Pr 1 :=
  L.effective_refutation_iff_of_presentation

example {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {D : 𝚺ᴬ₁.Semisentence 1} (rules : ProvRules D V) :
    Provable (effectiveTheory D) (^⊥ : V) ↔ D.val.Evalb ![(1 : V)] :=
  rules.intLogic.effective_refutation_iff.trans (rules.intLogic.sigma1_eval 1).symm

example {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    (L : IntLogic V) (p : V) :
    L.S.Prov p ↔ L.D.val.Evalb ![p] := L.prov_iff p
