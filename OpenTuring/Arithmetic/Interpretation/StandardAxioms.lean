module
public import OpenTuring.Arithmetic.Interpretation.AxStep
public import OpenTuring.Arithmetic.Interpretation.StandardSyntax
@[expose] public section

namespace OpenTuring.Arithmetic.Interpretation

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {Target : Language} (ι : Interp Target)

/-- `∀e (Mark e → Ĵσ)` for a sentence `σ`, as a proposition. -/
def kaxP (σ : Sentence ℒₒᵣ) : Proposition Target :=
  ∀¹ (∼tplFor ι.mark ![#0] ⋎ Jx ι #0 (Rew.castLE (by simp : 0 ≤ 1) ▹ (Rewriting.emb σ : Proposition ℒₒᵣ)))

section
variable [Target.Encodable] [Target.LORDefinable]
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
open Bootstrapping Bootstrapping.Arithmetic OpenTuring.Arithmetic.Interpretation

theorem quote_kaxP (σ : Sentence ℒₒᵣ) : (⌜kaxP ι σ⌝ : V) = kax ι (⌜σ⌝ : V) := by
  simp [kaxP, kax, jhat, markAt, imp, quote_neg', quote_tpl, quote_Jx, Semiformula.quote_castLE,
    Sentence.quote_def, Semiterm.quote_def, Matrix.vecHead, Matrix.vecTail]

end

end OpenTuring.Arithmetic.Interpretation
