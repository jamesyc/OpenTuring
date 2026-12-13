module
public import OpenTuring.Calculus.CGB2.BeforeAX.Internal.Compiler
public import OpenTuring.ClassicalProof.CGB2Iso
public import OpenTuring.Calculus.CGB2.BeforeAX.Core
open OpenTuring.Encoding.Pairing

@[expose] public section

namespace OpenTuring.Calculus.CGB2.BeforeAX.Internal
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model
open OpenTuring.Calculus.CGB2.Proof
open OpenTuring.Calculus.CGB2
open OpenTuring.Encoding.Pairing.Cantor
variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA) {E : AxiomPrefix A}
include hPA

theorem triangle_quote (n : Nat) : triA A (ofNatA A n) = ofNatA A (triangle n) := by
  induction n with
  | zero => exact pa_tri_zero hPA
  | succ n ih =>
    simp only [pa_ofNat_succ, pa_tri_succ hPA, ih, triangle]
    exact pa_ofNat_add hPA (triangle n) (n + 1)

theorem pair_quote (x y : Nat) :
    pairC A (ofNatA A x) (ofNatA A y) = ofNatA A (Cantor.pair x y) := by
  rw [pairC, cPairA, pa_ofNat_add hPA, Nat.add_comm y x, triangle_quote hPA,
    pa_ofNat_add hPA, Cantor.pair_as_triangle]

theorem imp_quote (a b : Nat) : cISwA A (ofNatA A a) (ofNatA A b) = ofNatA A (cI a b) := by
  simp only [cISwA, cI, pair_quote hPA, pa_ofNat_mul hPA, pa_ofNat_add hPA]

theorem all_quote (x a : Nat) : cQSwA A (ofNatA A x) (ofNatA A a) = ofNatA A (cQ x a) := by
  simp only [cQSwA, cQ, pair_quote hPA, pa_ofNat_mul hPA, pa_ofNat_add hPA]

theorem mem_quote (x y : Nat) : cMSwA A (ofNatA A x) (ofNatA A y) = ofNatA A (cM x y) := by
  simp only [cMSwA, cM, pair_quote hPA, pa_ofNat_mul hPA, pa_ofNat_add hPA]

theorem neq_quote (x y : Nat) : cESwA A (ofNatA A x) (ofNatA A y) = ofNatA A (cE x y) := by
  simp only [cESwA, cE, pair_quote hPA, pa_ofNat_mul hPA, pa_ofNat_add hPA]

theorem a16_quote (a d h : Nat) :
    cAxA16SwA A (ofNatA A a) (ofNatA A d) (ofNatA A h) = ofNatA A (cAxA16 a d h) := by
  simp only [cAxA16SwA, cAxA16, cFA, imp_quote hPA, all_quote hPA]

theorem a5_quote (a d h : Nat) :
    cAxA5'SwA A (ofNatA A a) (ofNatA A d) (ofNatA A h) = ofNatA A (cAxA5' a d h) := by
  simp only [cAxA5'SwA, cAxA5', imp_quote hPA, all_quote hPA]

theorem a2_quote (d h : Nat) :
    cAxA2SwA A (ofNatA A d) (ofNatA A h) = ofNatA A (cAxA2 d h) := by
  simp only [cAxA2SwA, cAxA2, cFA, imp_quote hPA, all_quote hPA, neq_quote hPA]

theorem a7_quote (a d h u : Nat) :
    cAxA7SwA A (ofNatA A a) (ofNatA A d) (ofNatA A h) (ofNatA A u) = ofNatA A (cAxA7 a d h u) := by
  simp only [cAxA7SwA, cAxA7, imp_quote hPA]

theorem gate_quote (a d h : Nat) :
    cAxGSwA A (ofNatA A a) (ofNatA A d) (ofNatA A h) = ofNatA A (cAxG a d h) := by
  simp only [cAxGSwA, cAxG, cVMQSwA, cVMQ, cA34QSwA, cA34Q, cCoreQSwA, cCoreQ,
    cHPSwA, cHP, cHSSwA, cHS, cSubQSwA, cSubQ, cHBSwA, cHB,
    cFA, imp_quote hPA, all_quote hPA, mem_quote hPA, neq_quote hPA]

theorem compiles_base_quote (reset : Reset E)
    {p : Nat} (proof : CGB2Proof p) : Compiles E (ofNatA A p) := by
  induction proof with
  | ax0 => exact compiles_zero hPA
  | axA16 a d h => simpa only [a16_quote hPA] using compiles_a16 (E := E) hPA (ofNatA A a) (ofNatA A d) (ofNatA A h)
  | axA5' a d h => simpa only [a5_quote hPA] using compiles_a5 (E := E) hPA (ofNatA A a) (ofNatA A d) (ofNatA A h)
  | axA2 d h => simpa only [a2_quote hPA] using compiles_a2 (E := E) hPA (ofNatA A d) (ofNatA A h)
  | axA7 a d h u hu => simpa only [a7_quote hPA] using compiles_a7 (E := E) hPA (ofNatA A a) (ofNatA A d) (ofNatA A h) (ofNatA A u) ((pa_ofNat_le_iff hPA).mpr hu)
  | axG a d h ad ah =>
    simpa only [gate_quote hPA] using compiles_gate (E := E) hPA (ofNatA A a) (ofNatA A d) (ofNatA A h)
      (fun same => ad (pa_ofNat_inj hPA same)) (fun same => ah (pa_ofNat_inj hPA same))
  | mp _ _ hi ha => exact compiles_mp hPA reset (by simpa only [imp_quote hPA] using hi) ha
  | gen x _ ih => simpa only [all_quote hPA] using compiles_gen hPA reset (ofNatA A x) ih

/-- Reuse a standard extension derivation when each quoted finite axiom
belongs to the model-valued prefix. The prefixes may have different lengths. -/
theorem compiles_native_quote (reset : Reset E)
    (nativeE : OpenTuring.Calculus.CGB2.AxiomPrefix Nat)
    (quoted : ∀ p ∈ nativeE.entries, ofNatA A p ∈ E.entries)
    {p : Nat} (proof : OpenTuring.Calculus.CGB2.BeforeAX.Derives nativeE p) : Compiles E (ofNatA A p) := by
  induction proof with
  | base h => exact compiles_base_quote hPA reset h
  | «axiom» member => exact compiles_axiom hPA (quoted _ member)
  | mp _ _ hi ha => exact compiles_mp hPA reset (by simpa only [imp_quote hPA] using hi) ha
  | gen x _ ih => simpa only [all_quote hPA] using compiles_gen hPA reset (ofNatA A x) ih

theorem fst_calc_quote (n : Nat) :
    fstC A (ofNatA A n) = ofNatA A (OpenTuring.Encoding.Pairing.Cantor.unpairLeft n) := by
  have paired := pair_quote hPA (OpenTuring.Encoding.Pairing.Cantor.unpairLeft n)
    (OpenTuring.Encoding.Pairing.Cantor.unpairRight n)
  simp only [OpenTuring.Encoding.Pairing.Cantor.unpairLeft, OpenTuring.Encoding.Pairing.Cantor.unpairRight,
    OpenTuring.Encoding.Pairing.Cantor.pair_unpair] at paired
  rw [← paired, pa_fstC_pairC hPA]
  rfl

theorem snd_calc_quote (n : Nat) :
    sndC A (ofNatA A n) = ofNatA A (OpenTuring.Encoding.Pairing.Cantor.unpairRight n) := by
  have paired := pair_quote hPA (OpenTuring.Encoding.Pairing.Cantor.unpairLeft n)
    (OpenTuring.Encoding.Pairing.Cantor.unpairRight n)
  simp only [OpenTuring.Encoding.Pairing.Cantor.unpairLeft, OpenTuring.Encoding.Pairing.Cantor.unpairRight,
    OpenTuring.Encoding.Pairing.Cantor.pair_unpair] at paired
  rw [← paired, pa_sndC_pairC hPA]
  rfl

theorem divmod_four_quote (n : Nat) :
    divA A (ofNatA A n) (ofNatA A 4) = ofNatA A (n / 4) ∧
    modA A (ofNatA A n) (ofNatA A 4) = ofNatA A (n % 4) := by
  apply pa_div_eq_of_eq_mul_add hPA
  · intro zero
    have impossible := pa_ofNat_inj hPA (zero.trans (pa_ofNat_zero (A := A)).symm)
    contradiction
  · rw [pa_ofNat_mul hPA, pa_ofNat_add hPA, Nat.div_add_mod]
  · exact (pa_ofNat_lt_iff hPA).mpr (Nat.mod_lt n (by decide))

/-- Standard quotation commutes with the proved code involution. This is a
structural induction on the code, not evaluation of a large numeral. -/
theorem swap_quote (n : Nat) : swA A hPA (ofNatA A n) = ofNatA A (OpenTuring.ClassicalProof.CGB2Iso.sw n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases small : n < 4
    · rw [pa_swA_lt4 hPA ((pa_ofNat_lt_iff hPA).mpr small), OpenTuring.ClassicalProof.CGB2Iso.sw_lt4 small]
    · have large : 4 ≤ n := Nat.le_of_not_gt small
      have sub : subA A (ofNatA A n) (ofNatA A 4) = ofNatA A (n - 4) :=
        pa_sub_eq_of_add_eq hPA (by rw [pa_ofNat_add hPA, Nat.add_sub_of_le large])
      have leftSmall : OpenTuring.Encoding.Pairing.Cantor.unpairLeft ((n - 4) / 4) < n := by
        have bound : OpenTuring.Encoding.Pairing.Cantor.unpairLeft ((n - 4) / 4) ≤ (n - 4) / 4 :=
          OpenTuring.Encoding.Pairing.Cantor.unpair_left_le _
        omega
      have rightSmall : OpenTuring.Encoding.Pairing.Cantor.unpairRight ((n - 4) / 4) < n := by
        have bound : OpenTuring.Encoding.Pairing.Cantor.unpairRight ((n - 4) / 4) ≤ (n - 4) / 4 :=
          OpenTuring.Encoding.Pairing.Cantor.unpair_right_le _
        omega
      rw [pa_swA_ge4 hPA ((pa_ofNat_le_iff hPA).mpr large), sub,
        (divmod_four_quote hPA (n - 4)).1, (divmod_four_quote hPA (n - 4)).2,
        fst_calc_quote hPA, snd_calc_quote hPA, ih _ leftSmall, ih _ rightSmall,
        pair_quote hPA, pa_ofNat_mul hPA, pa_ofNat_add hPA, pa_ofNat_add hPA]
      congr 1
      conv_rhs => rw [OpenTuring.ClassicalProof.CGB2Iso.sw, dite_eq_right small]

end OpenTuring.Calculus.CGB2.BeforeAX.Internal
