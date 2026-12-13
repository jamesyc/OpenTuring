module

public import OpenTuring.Theory.ZF.ORear.SevenHead.Decoding
public import OpenTuring.Theory.ZF.ORear.SevenHead.Codes

/-! Realize the compact syntactic decoder in any arithmetic structure satisfying
Foundation PA, including arithmetic structures with nonstandard elements. -/

@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.SevenHead.Calibration
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.ClassicalProof.Arithmetic.Internal
attribute [local instance] OpenTuring.Arithmetic.NativePA.arithmeticStructure
open OpenTuring.Theory.ZF.ORear.Internal
open OpenTuring.Theory.ZF.ORear.SevenHead.FFLCompactCodes
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAModel V := OpenTuring.Arithmetic.NativePA.model
local notation "N" => PAM V
local notation "ops" => OpenTuring.Internal.codes (V := V)
local notation "old" => CompactSyntax.decode (M := V)

private theorem pair_bound (a b t : N) :
    a ≤ 4 * mPair a b + t ∧ b ≤ 4 * mPair a b + t := by
  have hp : mPair a b ≤ 4 * mPair a b + t := ⟨3 * mPair a b + t, by ring⟩
  exact ⟨(le_mPair_left _ _).trans hp,(le_mPair_right _ _).trans hp⟩

private theorem imp_bound (a b : N) : a ≤ CompactSyntax.imp a b ∧ b ≤ CompactSyntax.imp a b := by
  have h := pair_bound b a 0
  simpa [CompactSyntax.imp] using And.symm h

private theorem imp_equiv (K a b : N) : NDProvA (ZFAxA (M := V)) 0
    (fIffA (relKA K (old (CompactSyntax.imp a b))) (fImpA (relKA K (old a)) (relKA K (old b)))) := by
  by_cases hc : CompactSyntax.imp a b = 0
  · obtain ⟨rfl,rfl⟩ := (CompactSyntax.imp_eq_zero_iff _ _).mp hc
    rw [hc, CompactSyntax.decode_zero]
    unfold CompactSyntax.truth
    rw [relKA_imp]
    exact ndProvA_iffI (ndProvA_impI (ndProvA_id _ _ _)) (ndProvA_impI (ndProvA_id _ _ _))
  · rw [CompactSyntax.decode_imp _ _ hc, relKA_imp]
    exact ndProvA_iffRefl _ _ _

/-- The concrete, verified interpretation of all four old constructors. -/
noncomputable def compactDecoding : Decoding V V ops where
  label := wrap
  decode a := old (wrap a)
  bot_eq := by
    have h : wrap (1 : V) = (1 : N) := PAM.ext raw_one.symm
    change old (wrap (1 : V)) = fBotA V
    rw [h, CompactSyntax.decode_one]
  mem_eq a b := by
    change old (wrap (OpenTuring.Internal.mem a b)) = _
    rw [wrap_mem, CompactSyntax.decode_mem]
    rfl
  eq_eq a b := by
    change old (wrap (OpenTuring.Internal.eqc a b)) = _
    rw [wrap_eqc, CompactSyntax.decode_eqc]
  all_eq a b := by
    change old (wrap (OpenTuring.Internal.all a b)) = _
    rw [wrap_all, CompactSyntax.decode_all]
  imp_congr K a b := by
    change NDProvA _ 0 (fIffA (relKA K (old (wrap (OpenTuring.Internal.imp a b)))) _)
    rw [wrap_imp]
    exact imp_equiv _ _ _
  fresh_bound a := CompactSyntax.fresh_decode_le _
  imp_left a b := by exact (wrap_imp a b).symm ▸ (imp_bound (wrap a) (wrap b)).1
  imp_right a b := by exact (wrap_imp a b).symm ▸ (imp_bound (wrap a) (wrap b)).2
  mem_left a b := by exact (wrap_mem a b).symm ▸ (pair_bound (wrap b) (wrap a) 1).2
  mem_right a b := by exact (wrap_mem a b).symm ▸ (pair_bound (wrap b) (wrap a) 1).1
  eq_left a b := by exact (wrap_eqc a b).symm ▸ (pair_bound (wrap b) (wrap a) 3).2
  eq_right a b := by exact (wrap_eqc a b).symm ▸ (pair_bound (wrap b) (wrap a) 3).1
  all_left a b := by exact (wrap_all a b).symm ▸ (pair_bound (wrap a) (wrap b) 2).1
  all_right a b := by exact (wrap_all a b).symm ▸ (pair_bound (wrap a) (wrap b) 2).2

end OpenTuring.Theory.ZF.ORear.SevenHead.Calibration
