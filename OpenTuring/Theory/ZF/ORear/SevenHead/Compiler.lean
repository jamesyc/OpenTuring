module
public import OpenTuring.Theory.ZF.ORear.SevenHead.TraceInduction
public import OpenTuring.Theory.ZF.ORear.SevenHead.Axioms
public import OpenTuring.Theory.ZF.ORear.SevenHead.Codes

/-! Compile every internal proof list accepted by the source checker.
The chosen fresh-variable reserve is eight labels above each actual line
of the source proof. The reserve remains fixed across all proof steps. -/
@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.SevenHead.CompactProof
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.ClassicalProof.Arithmetic.Internal
attribute [local instance] OpenTuring.Arithmetic.NativePA.arithmeticStructure
open OpenTuring.Theory.ZF.ORear.Internal
open OpenTuring.Halting
open OpenTuring.Theory.ZF.ORear.SevenHead.FFLCompactCodes
variable {A : Type} [ORingStructure A] [A↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAModel A := OpenTuring.Arithmetic.NativePA.model

/-- The only input to proof-list compilation is correctness of the source
axiom templates. The inference rules and the exit at falsity are verified here. -/
theorem compile_trace
    (head : ∀ (K : PAM A) (x : A), wrap x + 8 ≤ K → cAxiom x →
      Line K (CompactSyntax.decode (wrap x)))
    (h : D.val.Evalb ![(1 : A)]) :
    NDProvA (ZFAxA (M := A)) 0 (fBotA A) := by
  obtain ⟨T,valid,occurs⟩ := (D_iff (1 : A)).mp h
  let K : PAM A := wrap T + 10
  have hi {x : A} (hx : x < T) : wrap x < K :=
    lt_of_lt_of_le (wrap_lt.mpr hx) (le_add_right_pam _ _)
  have hm {x : A} (hx : x < T) : wrap x + 8 ≤ K := by
    exact add_le_add_pam (wrap_lt.mpr hx).le
      (by simpa only [Nat.cast_ofNat] using (natCast_le_iff.mpr (by decide : 8 ≤ 10) :
        ((8 : Nat) : PAM A) ≤ ((10 : Nat) : PAM A)))
  let P (x : A) := Line K (CompactSyntax.decode (wrap x))
  have defP : ℒₒᵣ-predicate P :=
    OpenTuring.Arithmetic.NativePA.definable_raw (line_definable (paFun_const K)
      (CompactSyntax.paFun_decode (paFun_proj (M := A) (0 : Fin 1)))).toFinite
  have hg : P 1 := by
    apply fold_trace T defP (fun hx => head K _ (hm hx)) _ _ valid occurs
    · intro x y hy px pxy
      change Line K (CompactSyntax.decode (wrap x)) at px
      change Line K (CompactSyntax.decode (wrap (OpenTuring.Internal.imp x y))) at pxy
      change Line K (CompactSyntax.decode (wrap y))
      rw [wrap_imp] at pxy
      by_cases hz : CompactSyntax.imp (wrap x) (wrap y) = 0
      · rw [(CompactSyntax.imp_eq_zero_iff _ _).mp hz |>.2,CompactSyntax.decode_zero]
        exact line_top _
      · rw [CompactSyntax.decode_imp _ _ hz] at pxy
        exact line_mp stagesKitA ((CompactSyntax.fresh_decode_le _).trans (hi hy).le) px pxy
    · intro i x hx px
      change Line K (CompactSyntax.decode (wrap (OpenTuring.Internal.all i x)))
      rw [wrap_all, CompactSyntax.decode_all]
      exact line_gen (hi (lt_of_le_of_lt (le_all_l x (le_refl i)) hx)) px
  have h1 : wrap (1 : A) = 1 := by apply PAM.ext; change (1 : A) = 0+1; rw [zero_add]
  unfold P at hg
  rw [h1, CompactSyntax.decode_one] at hg
  exact line_bot hg

/-- Transport the internal seven-head refutation through the cumulative-stage
interpretation into O'Rear natural deduction, including nonstandard traces. -/
theorem refutation (h : D.val.Evalb ![(1 : A)]) :
    NDProvA (ZFAxA (M := A)) 0 (fBotA A) :=
  compile_trace (Calibration.compact_axiom_line (A := A)) h

end OpenTuring.Theory.ZF.ORear.SevenHead.CompactProof
