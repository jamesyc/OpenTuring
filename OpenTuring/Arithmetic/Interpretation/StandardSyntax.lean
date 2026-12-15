module
public import OpenTuring.Arithmetic.Interpretation.OrdinarySyntax
public import OpenTuring.Arithmetic.Interpretation.Equations
@[expose] public section
/-! # The marker translation of standard formulas, outside

`GxFor ι ε t` and `Jx ι ε p` mirror the internal term graph `G` and formula translation `J` on
standard terms and formulas, so that `⌜Jx ι ε p⌝ = J ι ⌜ε⌝ n ⌜p⌝` in every model
(`quote_Jx`). -/
namespace OpenTuring.Arithmetic.Interpretation

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {Target : Language} (ι : Interp Target)


section
variable [Target.Encodable] [Target.LORDefinable]
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
open Bootstrapping Bootstrapping.Arithmetic OpenTuring.Arithmetic.Interpretation

lemma quote_tpl {k n : ℕ} (φ : Semisentence Target k) (w : Fin k → Semiterm Target ℕ n) :
    (⌜tplFor φ w⌝ : V) =
      subst Target (SemitermVec.val fun i => (⌜w i⌝ : Bootstrapping.Semiterm V Target n)) (tq φ : V) := by
  simp [tplFor, Semiformula.quote_def, tq_eq, Sentence.quote_def]

lemma vec_bvars_eq {n d : ℕ} (b : V) (hb : len b = n) (hnth : ∀ i < (n : V), b.[i] = ^#(i + d)) :
    SemitermVec.val (fun j : Fin n =>
      (⌜(#(j.addNat d) : Semiterm Target ℕ (n + d))⌝ : Bootstrapping.Semiterm V Target (n + d))) = b := by
  apply nth_ext (by simp [hb])
  intro i hi
  have hi' : i < (n : V) := by simpa using hi
  obtain ⟨j, rfl⟩ := eq_nat_of_lt_nat hi'
  have hj : j < n := by exact_mod_cast hi'
  rw [hnth _ hi', show ((j : ℕ) : V) = ((⟨j, hj⟩ : Fin n) : ℕ) from rfl, SemitermVec.val_nth_eq]
  simp

lemma val_pushV (d : ℕ) {n : ℕ} (k : Fin (n + d)) :
    SemitermVec.val (fun i => (⌜pushVFor (Target := Target) (ξ := ℕ) d k i⌝ : Bootstrapping.Semiterm V Target (n + d))) =
      ^#((k : ℕ) : V) ∷ boundVars (Target := Target) d (n : V) := by
  rw [SemitermVec.val_succ]
  have ht : (Matrix.vecTail fun i => (⌜pushVFor (Target := Target) (ξ := ℕ) d k i⌝ : Bootstrapping.Semiterm V Target (n + d))) =
      fun j : Fin n => (⌜(#(j.addNat d) : Semiterm Target ℕ (n + d))⌝ : Bootstrapping.Semiterm V Target (n + d)) := by
    funext j; simp [Matrix.vecTail, pushVFor]
  rw [ht, vec_bvars_eq _ (by simp) (fun i hi => nth_boundVars (Target := Target) d hi)]
  simp [pushVFor, Matrix.vecHead]

lemma quote_subst_pushV (d : ℕ) {n : ℕ} (φ : Semiformula Target ℕ (n + 1)) (k : Fin (n + d)) :
    (⌜φ ⇜ pushVFor d k⌝ : V) = subst Target (^#((k : ℕ) : V) ∷ boundVars (Target := Target) d (n : V)) (⌜φ⌝ : V) := by
  rw [Semiformula.quote_def, Semiformula.typed_quote_substs, Bootstrapping.Semiformula.val_substs,
    val_pushV, ← Semiformula.quote_def]

theorem quote_Gx {n : ℕ} (ε : Semiterm Target ℕ n) (t : Semiterm ℒₒᵣ ℕ n) :
    (⌜GxFor ι ε t⌝ : V) = G ι (⌜ε⌝ : V) (n : V) (⌜t⌝ : V) := by
  induction t with
  | bvar z =>
    simp [GxFor, quote_tpl, CodedRelational.eqAt, bs, Semiterm.quote_def, Matrix.vecHead, Matrix.vecTail]
  | fvar x =>
    simp [GxFor, quote_tpl, CodedRelational.eqAt, bs, Semiterm.quote_def, Matrix.vecHead, Matrix.vecTail]
  | func f v ih =>
    cases f with
    | zero =>
      simp [GxFor, quote_tpl, Semiterm.quote_def, Matrix.vecHead, Matrix.vecTail]
      erw [quote_func_zero]
      rw [← qqZero_eq_qqFunc, G_zero]; simp [un, bs]
    | one =>
      simp [GxFor, quote_tpl, Semiterm.quote_def, Matrix.vecHead, Matrix.vecTail]
      erw [quote_func_one]
      rw [← qqOne_eq_qqFunc, G_one]; simp [un, bs]
    | add =>
      have h2 : 2 % (n + 1 + 1 + 1) = 2 := Nat.mod_eq_of_lt (by omega)
      simp only [GxFor, Semiformula.quote_ex, Semiformula.quote_and, quote_subst_pushV, quote_tpl, ih]
      simp [Semiterm.quote_def, Matrix.vecHead, Matrix.vecTail, h2]
      erw [quote_func_add]
      rw [show (^func 2 (addIndex : V) ((⌜v 0⌝ : Bootstrapping.Semiterm V ℒₒᵣ n).val ∷
        (⌜v 1⌝ : Bootstrapping.Semiterm V ℒₒᵣ n).val ∷ 0)) = (⌜v 0⌝ : Bootstrapping.Semiterm V ℒₒᵣ n).val ^+
        (⌜v 1⌝ : Bootstrapping.Semiterm V ℒₒᵣ n).val from rfl, G_add ι (by simp) (by simp), binG]
      simp [bs]
    | mul =>
      have h2 : 2 % (n + 1 + 1 + 1) = 2 := Nat.mod_eq_of_lt (by omega)
      simp only [GxFor, Semiformula.quote_ex, Semiformula.quote_and, quote_subst_pushV, quote_tpl, ih]
      simp [Semiterm.quote_def, Matrix.vecHead, Matrix.vecTail, h2]
      erw [quote_func_mul]
      rw [show (^func 2 (mulIndex : V) ((⌜v 0⌝ : Bootstrapping.Semiterm V ℒₒᵣ n).val ∷
        (⌜v 1⌝ : Bootstrapping.Semiterm V ℒₒᵣ n).val ∷ 0)) = (⌜v 0⌝ : Bootstrapping.Semiterm V ℒₒᵣ n).val ^*
        (⌜v 1⌝ : Bootstrapping.Semiterm V ℒₒᵣ n).val from rfl, G_mul ι (by simp) (by simp), binG]
      simp [bs]

lemma quote_neg' {n : ℕ} (φ : Semiformula Target ℕ n) : (⌜∼φ⌝ : V) = neg Target (⌜φ⌝ : V) := by
  simp [Semiformula.quote_def]

lemma quote_rel_eqI : (⌜(Language.ORing.Rel.eq : (ℒₒᵣ).Rel 2)⌝ : V) = eqIndex := rfl
lemma quote_rel_ltI : (⌜(Language.ORing.Rel.lt : (ℒₒᵣ).Rel 2)⌝ : V) = ltIndex := rfl

lemma quote_atomJx {n : ℕ} (ε : Semiterm Target ℕ n) (r : Language.ORing.Rel 2) (t₀ t₁ : Semiterm ℒₒᵣ ℕ n) :
    (⌜atomJx ι ε r t₀ t₁⌝ : V) = atomJ ι (⌜ε⌝ : V) (n : V) (⌜r⌝ : V) (⌜t₀⌝ : V) (⌜t₁⌝ : V) := by
  simp only [atomJx, Semiformula.quote_ex, Semiformula.quote_and, quote_subst_pushV, quote_tpl,
    quote_Gx]
  cases r
  · simp [atomJ, relT, relTx, quote_rel_eqI, Semiterm.quote_def, Matrix.vecHead, Matrix.vecTail, bs]
  · simp [atomJ, relT, relTx, quote_rel_ltI, eqIndex_ne_ltIndex.symm, Semiterm.quote_def,
      Matrix.vecHead, Matrix.vecTail, bs]

theorem quote_Jx {n : ℕ} (p : Semiformula ℒₒᵣ ℕ n) : ∀ ε : Semiterm Target ℕ n,
    (⌜Jx ι ε p⌝ : V) = J ι (⌜ε⌝ : V) (n : V) (⌜p⌝ : V) := by
  induction p using Semiformula.rec' with
  | hverum => intro ε; simp [Jx]
  | hfalsum => intro ε; simp [Jx]
  | hrel r v =>
    intro ε
    rename_i k
    match k, r with
    | 2, r =>
      have hR : (ℒₒᵣ).IsRel ((2 : ℕ) : V) (⌜r⌝ : V) := by cases r <;> simp [quote_rel_eqI, quote_rel_ltI]
      simp only [Jx, quote_atomJx]
      rw [Semiformula.quote_rel, J_rel hR (by simp)]
      simp [Semiterm.quote_def, Matrix.vecHead, Matrix.vecTail]
  | hnrel r v =>
    intro ε
    rename_i k
    match k, r with
    | 2, r =>
      have hR : (ℒₒᵣ).IsRel ((2 : ℕ) : V) (⌜r⌝ : V) := by cases r <;> simp [quote_rel_eqI, quote_rel_ltI]
      simp only [Jx, quote_neg', quote_atomJx]
      rw [Semiformula.quote_nrel, J_nrel hR (by simp)]
      simp [Semiterm.quote_def, Matrix.vecHead, Matrix.vecTail]
  | hand p q ihp ihq =>
    intro ε
    simp [Jx, ihp, ihq, J_and (Semiformula.quote_isSemiformula p).isUFormula
      (Semiformula.quote_isSemiformula q).isUFormula]
  | hor p q ihp ihq =>
    intro ε
    simp [Jx, ihp, ihq, J_or (Semiformula.quote_isSemiformula p).isUFormula
      (Semiformula.quote_isSemiformula q).isUFormula]
  | hall p ih =>
    intro ε
    rw [Semiformula.quote_all, J_all (Semiformula.quote_isSemiformula p).isUFormula]
    simp [Jx, ih, quote_tpl, quote_neg', un, bs, Semiterm.quote_def, Matrix.vecHead, Matrix.vecTail]
  | hexs p ih =>
    intro ε
    rw [Semiformula.quote_ex, J_exs (Semiformula.quote_isSemiformula p).isUFormula]
    simp [Jx, ih, quote_tpl, un, bs, Semiterm.quote_def, Matrix.vecHead, Matrix.vecTail]

end

end OpenTuring.Arithmetic.Interpretation
