module
public import OpenTuring.Calculus.CGB2.Certificates.Formula

open OpenTuring.Encoding.Pairing (modelCantor modelCantor_unique)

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

theorem modelsPA : (PAM V) ⊨ PA := OpenTuring.ClassicalProof.Arithmetic.Internal.pam_models_PA (M := V)

@[simp] lemma raw_ofNatA (n : Nat) : (ofNatA (PAM V) n).raw = (n : V) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (ofNatA (PAM V) n).raw + 1 = ((n + 1 : Nat) : V)
    rw [ih, Nat.cast_succ]

section
omit [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

@[simp] lemma raw_zeroA : (zeroA (PAM V)).raw = (0 : V) := rfl
@[simp] lemma raw_succA (a : PAM V) : (succA (PAM V) a).raw = a.raw + 1 := rfl
@[simp] lemma raw_addA (a b : PAM V) : (addA (PAM V) a b).raw = a.raw + b.raw := rfl
@[simp] lemma raw_mulA (a b : PAM V) : (mulA (PAM V) a b).raw = a.raw * b.raw := rfl

end

@[simp] lemma leA_raw (a b : PAM V) : leA (PAM V) a b ↔ a.raw ≤ b.raw := by
  constructor
  · rintro ⟨d, eq⟩
    have same : a.raw + d.raw = b.raw := congrArg PAM.raw eq
    rw [← same]; simp
  · intro h
    exact ⟨⟨b.raw - a.raw⟩, PAM.ext (add_tsub_self_of_le h)⟩

@[simp] lemma ltA_raw (a b : PAM V) : ltA (PAM V) a b ↔ a.raw < b.raw := by
  simp only [pa_lt_iff_le_and_ne modelsPA, leA_raw, lt_iff_le_and_ne, ne_eq, PAM.ext_iff]

@[simp] lemma raw_cPairA (a b : PAM V) :
    (cPairA (PAM V) a b).raw = modelCantor b.raw a.raw := by
  apply modelCantor_unique
  have tri := congrArg PAM.raw (pa_mul_two_tri modelsPA (addA (PAM V) a b))
  simp only [raw_mulA, raw_ofNatA, Nat.cast_ofNat, raw_addA, raw_succA] at tri
  change 2 * ((triA (PAM V) (addA (PAM V) a b)).raw + a.raw) =
    (b.raw + a.raw) * (b.raw + a.raw + 1) + 2 * a.raw
  rw [mul_add, tri, add_comm b.raw a.raw]

@[simp] lemma raw_pairC (a b : PAM V) :
    (pairC (PAM V) a b).raw = modelCantor a.raw b.raw := raw_cPairA _ _

@[simp] lemma raw_betaA (a b i : PAM V) :
    (betaA (PAM V) a b i).raw = beta a.raw b.raw i.raw := by
  let modulus := succA (PAM V) (mulA (PAM V) (succA (PAM V) i) b)
  change (modA (PAM V) a modulus).raw = a.raw % modulus.raw
  have nonzero : modulus ≠ zeroA (PAM V) := (basicLaws_of_model modelsPA).succ_ne_zero _
  have below := (ltA_raw _ _).mp (pa_mod_lt modelsPA a modulus nonzero)
  have split := congrArg PAM.raw (pa_div_add_mod modelsPA a modulus nonzero)
  simp only [raw_addA, raw_mulA] at split
  calc
    _ = (modulus.raw * (divA (PAM V) a modulus).raw + (modA (PAM V) a modulus).raw) %
        modulus.raw := by
      symm
      simpa only [mul_comm] using mod_mul_add_of_lt (divA (PAM V) a modulus).raw modulus.raw below
    _ = _ := by rw [← split]

@[simp] lemma raw_cIA (a b : PAM V) :
    (cIA (PAM V) a b).raw = node 4 a.raw b.raw := by simp only [cIA, node, raw_addA, raw_mulA, raw_ofNatA, raw_pairC, Nat.cast_ofNat]
@[simp] lemma raw_cQA (x a : PAM V) :
    (cQA (PAM V) x a).raw = node 5 a.raw x.raw := by simp only [cQA, node, raw_addA, raw_mulA, raw_ofNatA, raw_pairC, Nat.cast_ofNat]
@[simp] lemma raw_cMA (a b : PAM V) :
    (cMA (PAM V) a b).raw = node 6 a.raw b.raw := by simp only [cMA, node, raw_addA, raw_mulA, raw_ofNatA, raw_pairC, Nat.cast_ofNat]
@[simp] lemma raw_cEA (a b : PAM V) :
    (cEA (PAM V) a b).raw = node 7 a.raw b.raw := by simp only [cEA, node, raw_addA, raw_mulA, raw_ofNatA, raw_pairC, Nat.cast_ofNat]

end OpenTuring.Calculus.CGB2.Certificates.Formula
