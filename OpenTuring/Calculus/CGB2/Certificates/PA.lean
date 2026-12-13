module
public import OpenTuring.Calculus.CGB2.Certificates.Check
public import OpenTuring.Calculus.CGB2.Certificates.RawArithmetic

open OpenTuring.Encoding.Pairing (modelCantor modelCantor_injective)

@[expose] public section
set_option maxRecDepth 32768

namespace OpenTuring.Calculus.CGB2.Certificates.Formula
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Arithmetic.Model
open OpenTuring.ClassicalProof.Arithmetic (PAM PAStructure)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAStructure V := OpenTuring.Arithmetic.NativePA.arithmeticStructure V
local instance : OpenTuring.ClassicalProof.Arithmetic.PAModel V := OpenTuring.Arithmetic.NativePA.model

@[simp] lemma raw_cFA : (cFA (PAM V)).raw = (2 : V) := raw_ofNatA 2

@[simp] lemma raw_ax16 (a d h : PAM V) :
    (cAxA16A (PAM V) a d h).raw = ax16 a.raw d.raw h.raw := by simp [cAxA16A, ax16]
@[simp] lemma raw_ax2 (d h : PAM V) :
    (cAxA2A (PAM V) d h).raw = ax2 d.raw h.raw := by simp [cAxA2A, ax2]
@[simp] lemma raw_ax5 (a d h : PAM V) :
    (cAxA5'A (PAM V) a d h).raw = ax5 a.raw d.raw h.raw := by simp [cAxA5'A, ax5]
@[simp] lemma raw_ax7 (a d h u : PAM V) :
    (cAxA7A (PAM V) a d h u).raw = ax7 a.raw d.raw h.raw u.raw := by simp [cAxA7A, ax7]
@[simp] lemma raw_axG (a d h : PAM V) :
    (cAxGA (PAM V) a d h).raw = axG a.raw d.raw h.raw := by
  simp [cAxGA, cVMQA, cA34QA, cHBA, cSubQA, cHSA, cHPA, cCoreQA, axG,
    vacantMembership, extensionalityClause, hullBase, subsetClause, hullStep, hullPremise, hullCore]

omit [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private theorem exists_pam (P : PAM V → Prop) : (∃ x : PAM V, P x) ↔ ∃ x : V, P ⟨x⟩ := by
  constructor
  · rintro ⟨⟨x⟩, hx⟩
    exact ⟨x, hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨⟨x⟩, hx⟩

theorem validLine_iff (a b i : PAM V) :
    validLine a.raw b.raw i.raw ↔ IsCProofStepA (PAM V) a b i := by
  simp only [validLine, IsCProofStepA, leA_raw, ltA_raw, PAM.ext_iff, raw_betaA, raw_zeroA,
    raw_ax16, raw_ax2, raw_ax5, raw_ax7, raw_axG, raw_cIA, raw_cQA, exists_pam, ne_eq, PAM.ext_iff, exists_and_left]

theorem certified_iff (n p : PAM V) :
    certified n.raw p.raw ↔ CertC (PAM V) n p := by
  let len := cFstA (PAM V) n
  let payload := cSndA (PAM V) n
  let a := cFstA (PAM V) payload
  let b := cSndA (PAM V) payload
  have outer : n.raw = modelCantor payload.raw len.raw := by
    rw [← raw_cPairA, pa_cPair_cUnpair modelsPA n]
  have inner : payload.raw = modelCantor b.raw a.raw := by
    rw [← raw_cPairA, pa_cPair_cUnpair modelsPA payload]
  change certified n.raw p.raw ↔
    (∀ i : PAM V, leA (PAM V) i len → IsCProofStepA (PAM V) a b i) ∧
      betaA (PAM V) a b len = p
  simp only [← validLine_iff, leA_raw, PAM.ext_iff, raw_betaA]
  constructor
  · rintro ⟨length, pair, x, y, equation, layer, lines, finish⟩
    obtain ⟨rfl, rfl⟩ := modelCantor_injective (equation.symm.trans outer)
    obtain ⟨rfl, rfl⟩ := modelCantor_injective (layer.symm.trans inner)
    exact ⟨fun i hi => lines i.raw hi, finish.symm⟩
  · rintro ⟨lines, finish⟩
    exact ⟨len.raw, payload.raw, a.raw, b.raw, outer, inner, fun i hi => lines ⟨i⟩ hi, finish.symm⟩

theorem check_eval_iff (n p : V) :
    check.val.Evalb ![n,p] ↔ CertC (PAM V) ⟨n⟩ ⟨p⟩ :=
  (check_eval n p).trans (certified_iff ⟨n⟩ ⟨p⟩)

end OpenTuring.Calculus.CGB2.Certificates.Formula
