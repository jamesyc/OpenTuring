module

public import OpenTuring.Theory.ZF.ORear.SevenHead.CompactDecoding
public import OpenTuring.Theory.ZF.ORear.SevenHead.HeadProofs
public import OpenTuring.Calculus.SevenHead.Internal.TraceRules

/-! Dispatch all branches of the original arithmetic checker. Each branch
supplies an internal O'Rear natural deduction in the same PA model. -/

@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.SevenHead.Calibration
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.ClassicalProof.Arithmetic.Internal
attribute [local instance] OpenTuring.Arithmetic.NativePA.arithmeticStructure
open OpenTuring.Theory.ZF.ORear.Internal
open OpenTuring.Theory.ZF.ORear.SevenHead.FFLCompactCodes OpenTuring.Halting
variable {A : Type} [ORingStructure A] [A↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAModel A := OpenTuring.Arithmetic.NativePA.model

/-- Every compact axiom with bounded code decodes to an actual internal
natural-deduction proof under its canonical free-variable context. -/
theorem compact_axiom_line (K : PAM A) (x : A) (hx : (⟨x⟩ : PAM A) + 8 ≤ K) (hc : cAxiom x) :
    CompactProof.Line K (CompactSyntax.decode (⟨x⟩ : PAM A)) := by
  let D := compactDecoding (V := A)
  obtain ⟨a,d,h,u, hc⟩ := hc
  rcases hc with h0 | h6 | h5 | h4 | h3 | h2 | h1 | ⟨_,h8⟩ | ⟨had,hah,hg⟩
  · subst h0
    change CompactProof.Line K (CompactSyntax.decode (0 : PAM A))
    rw [CompactSyntax.decode_zero]
    exact CompactProof.line_top _
  · subst h6; exact D.head6 K d a h
  · subst h5; exact D.head5 K d h hx
  · subst h4; exact D.head4 K h d a hx
  · subst h3; exact D.head3 K h d a hx
  · subst h2; exact D.head2 K d a h hx
  · subst h1; exact D.head1 K d h hx
  · subst h8; exact D.rho8 K d a h u
  · subst hg
    exact D.gate K h d a (fun e => had (wrap_inj.mp e)) (fun e => hah (wrap_inj.mp e)) hx

end OpenTuring.Theory.ZF.ORear.SevenHead.Calibration
