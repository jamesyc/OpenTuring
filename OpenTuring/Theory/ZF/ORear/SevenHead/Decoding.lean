module
public import OpenTuring.Theory.ZF.ORear.SevenHead.Heads
public import OpenTuring.Theory.ZF.ORear.SevenHead.Hull
public import OpenTuring.Calculus.SevenHead.Generic.Logic
@[expose] public section
namespace OpenTuring.Theory.ZF.ORear.SevenHead.Calibration
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.ClassicalProof.Arithmetic.PAM
open OpenTuring.ClassicalProof.Arithmetic.Internal
open OpenTuring.Theory.ZF.ORear.Internal
open OpenTuring.Calculus.SevenHead.Generic
variable {M : Type} [PAStructure M] [PAModel M]
local notation "N" => PAM M
local notation "Der" => NDProvA (ZFAxA (M := M))

/-- The decoding laws needed to interpret a seven-head axiom template. The
exception at the zero implication is handled by provable equivalence. -/
structure Decoding (M : Type) [PAStructure M] [PAModel M] (V : Type) (ops : Codes V) where
  label : V → PAM M
  decode : V → PAM M
  bot_eq : decode ops.bot = fBotA M
  mem_eq (a b) : decode (ops.mem a b) = CraigHeads.memCode (label a) (label b)
  eq_eq (a b) : decode (ops.eq a b) = fEqA (label a) (label b)
  all_eq (a b) : decode (ops.all a b) = fAllA (label a) (decode b)
  imp_congr (K a b) : NDProvA (ZFAxA (M := M)) 0
    (fIffA (relKA K (decode (ops.imp a b))) (fImpA (relKA K (decode a)) (relKA K (decode b))))
  fresh_bound (a) : freshVarA (decode a) ≤ label a
  imp_left (a b) : label a ≤ label (ops.imp a b)
  imp_right (a b) : label b ≤ label (ops.imp a b)
  mem_left (a b) : label a ≤ label (ops.mem a b)
  mem_right (a b) : label b ≤ label (ops.mem a b)
  eq_left (a b) : label a ≤ label (ops.eq a b)
  eq_right (a b) : label b ≤ label (ops.eq a b)
  all_left (a b) : label a ≤ label (ops.all a b)
  all_right (a b) : label b ≤ label (ops.all a b)

namespace Decoding
variable {V : Type} {ops : Codes V} (D : Decoding M V ops)

/-- Evaluate the original generic code algebra together with an object-language
certificate relating its raw projection to its normalized formula. -/
structure Expression (K : N) where
  raw : V
  normalized : N
  correct : Der 0 (fIffA (relKA K (D.decode raw)) normalized)

noncomputable def atom (K : N) (v : V) : D.Expression K :=
  ⟨v,_,ndProvA_iffRefl _ _ _⟩

private theorem relMemCode (K x y : N) :
    relKA K (CraigHeads.memCode x y) = CraigHeads.memCode x y := by
  unfold CraigHeads.memCode
  split <;> simp

noncomputable def terms (K : N) : Codes (D.Expression K) where
  imp a b := ⟨ops.imp a.raw b.raw, fImpA a.normalized b.normalized,
    ndProvA_iffTrans (D.imp_congr K a.raw b.raw) (ndProvA_impCongr a.correct b.correct)⟩
  all a b := ⟨ops.all a.raw b.raw, Hull.qall K (D.label a.raw) b.normalized, by
    rw [D.all_eq,relKA_all]
    exact ndProvA_allCongr (ctxFreshA_zero _) (ndProvA_impCongr (ndProvA_iffRefl _ _ _) b.correct)⟩
  mem a b := ⟨ops.mem a.raw b.raw, CraigHeads.memCode (D.label a.raw) (D.label b.raw), by
    rw [D.mem_eq,relMemCode]
    exact ndProvA_iffRefl _ _ _⟩
  eq a b := ⟨ops.eq a.raw b.raw,fEqA (D.label a.raw) (D.label b.raw),by
    rw [D.eq_eq,relKA_eq]
    exact ndProvA_iffRefl _ _ _⟩
  bot := ⟨ops.bot,fBotA M,by rw [D.bot_eq,relKA_bot]; exact ndProvA_iffRefl _ _ _⟩

end Decoding
end OpenTuring.Theory.ZF.ORear.SevenHead.Calibration
