/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.ClassicalProof.Arithmetic.Translation
public import OpenTuring.Arithmetic.Model.Definability

/-! Named arithmetic definability over a signature, with no induction assumption.
The syntax bridge delegates arbitrary finite composition and closure to
`OpenTuring.FirstOrder.Definability`; there is one closure implementation. -/

@[expose] public section
namespace OpenTuring.ClassicalProof.Arithmetic.PAM
variable {M : Type*} [PAStructure M]

/-- Environment mapping `0..k-1` to `args` and `≥ k` to parameter assignment `v`. -/
def paEnv {k : ℕ} (v : ℕ → PAM M) (args : Fin k → PAM M) (x : ℕ) : PAM M :=
  if h : x < k then args ⟨x, h⟩ else v x

omit [PAStructure M] in
theorem paEnv_lt {k : ℕ} (v : ℕ → PAM M) (args : Fin k → PAM M) {x : ℕ} (h : x < k) :
    paEnv v args x = args ⟨x, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

omit [PAStructure M] in
theorem paEnv_ge {k : ℕ} (v : ℕ → PAM M) (args : Fin k → PAM M) {x : ℕ} (h : ¬ x < k) :
    paEnv v args x = v x :=
  dite_eq_right_of_eq_false (eq_false h)

omit [PAStructure M] in
theorem fin_snoc_lt {k : ℕ} {α : Type*} (args : Fin k → α) (a : α) {x : ℕ}
    (hx : x < k + 1) (hlt : x < k) :
    (Fin.snoc args a : Fin (k + 1) → α) ⟨x, hx⟩ = args ⟨x, hlt⟩ :=
  Fin.snoc_castSucc (α := fun _ ↦ α) a args ⟨x, hlt⟩

omit [PAStructure M] in
theorem fin_snoc_eq {k : ℕ} {α : Type*} (args : Fin k → α) (a : α)
    (hx : k < k + 1 := Nat.lt_succ_self k) :
    (Fin.snoc args a : Fin (k + 1) → α) ⟨k, hx⟩ = a :=
  Fin.snoc_last (α := fun _ ↦ α) a args

/-- `k`-ary first-order definability with parameters in `PAM M`. -/
def PADefN (k : ℕ) (P : (Fin k → PAM M) → Prop) : Prop :=
  ∃ (φ : PAFormula) (v : ℕ → PAM M), ∀ args : Fin k → PAM M,
    PAFormula.HoldsIn (paEnv v args) φ ↔ P args

/-- `k`-ary first-order definable function on `PAM M` (via its `(k + 1)`-ary graph). -/
def PAFunN (k : ℕ) (f : (Fin k → PAM M) → PAM M) : Prop :=
  PADefN (k + 1) fun args ↦ args (Fin.last k) = f (Fin.init args)

/-- Unary first-order definability on `PAM M`. -/
abbrev PADef1 (P : PAM M → Prop) : Prop :=
  PADefN 1 fun args ↦ P (args 0)

theorem paDefN_congr {k : ℕ} {P Q : (Fin k → PAM M) → Prop}
    (h : ∀ args, P args ↔ Q args) (hP : PADefN k P) : PADefN k Q := by
  rcases hP with ⟨φ, v, hφ⟩
  exact ⟨φ, v, fun args ↦ (hφ args).trans (h args)⟩

theorem paFunN_congr {k : ℕ} {f g : (Fin k → PAM M) → PAM M}
    (h : ∀ args, f args = g args) (hf : PAFunN k f) : PAFunN k g :=
  paDefN_congr (fun args ↦ by rw [h (Fin.init args)]) hf


open OpenTuring.FirstOrder OpenTuring.Arithmetic.Model
open OpenTuring.ClassicalProof.Arithmetic.Translation

/-- Term interpretation preserves finite definability of its free variables. -/
theorem term_finiteDefinable (t : PATerm) {n : ℕ}
    (env : (Fin n → PAM M) → ℕ → PAM M)
    (defined : ∀ x, FiniteDefinableFunction L_arith (PAM M) (fun xs => env xs x)) :
    FiniteDefinableFunction L_arith (PAM M) (fun xs => PATerm.evalIn (env xs) t) := by
  induction t with
  | var x => exact defined x
  | zero => exact .const 0
  | succ t ih => exact definable_succ.comp ih
  | add a b ha hb => exact definable_add.app₂ ha hb
  | mul a b ha hb => exact definable_mul.app₂ ha hb

/-- Named-variable formulas use the shared finite-arity closure calculus.
Updating a bound variable adds a fresh final slot before quantification. -/
theorem formula_finiteDefinable (φ : PAFormula) {n : ℕ}
    (env : (Fin n → PAM M) → ℕ → PAM M)
    (defined : ∀ x, FiniteDefinableFunction L_arith (PAM M) (fun xs => env xs x)) :
    FiniteDefinable L_arith (PAM M) (fun xs => PAFormula.HoldsIn (env xs) φ) := by
  induction φ generalizing n with
  | bot => exact .const False
  | eq a b => exact (term_finiteDefinable a env defined).eq (term_finiteDefinable b env defined)
  | and a b ha hb => exact (ha env defined).and (hb env defined)
  | or a b ha hb => exact (ha env defined).or (hb env defined)
  | imp a b ha hb => exact (ha env defined).imp (hb env defined)
  | all x φ ih | ex x φ ih =>
    have vars : ∀ y, FiniteDefinableFunction L_arith (PAM M)
        (fun xs : Fin (n + 1) → PAM M =>
          Function.update (env (Fin.init xs)) x (xs (Fin.last n)) y) := by
      intro y
      by_cases h : y = x
      · subst y
        simpa only [Function.update_self] using
          (FiniteDefinableFunction.proj (L := L_arith) (A := PAM M) (Fin.last n))
      · simpa only [Function.update_of_ne h, Fin.init_def, Function.comp_def] using
          (defined y).reindex Fin.castSucc
    first
    | exact FiniteDefinable.all (R := fun xs a =>
        PAFormula.HoldsIn (Function.update (env xs) x a) φ) (ih _ vars)
    | exact FiniteDefinable.ex (R := fun xs a =>
        PAFormula.HoldsIn (Function.update (env xs) x a) φ) (ih _ vars)

/-- Convert a named-formula witness to the generic finite-parameter language. -/
theorem PADefN.toFinite {n : ℕ} {P : (Fin n → PAM M) → Prop} (h : PADefN n P) :
    FiniteDefinable L_arith (PAM M) P := by
  obtain ⟨φ, v, hφ⟩ := h
  apply FiniteDefinable.equiv (fun xs => (hφ xs).symm)
  apply formula_finiteDefinable φ (fun xs => paEnv v xs)
  intro x
  by_cases hx : x < n
  · simpa only [paEnv, dite_eq_left hx] using
      (FiniteDefinableFunction.proj (L := L_arith) (A := PAM M) ⟨x, hx⟩)
  · simpa only [paEnv, dite_eq_right hx] using
      (FiniteDefinableFunction.const (L := L_arith) (n := n) (v x))

/-- Convert finite parameters to named variables without assuming arithmetic laws.
The argument and parameter blocks are permuted, including bound-variable names. -/
theorem PADefN.ofFinite {n : ℕ} {P : (Fin n → PAM M) → Prop}
    (h : FiniteDefinable L_arith (PAM M) P) : PADefN n P := by
  obtain ⟨k, ps, φ, hφ⟩ := h
  let σ : ℕ → ℕ := fun x => if x < k then x + n else if x < k + n then x - k else x
  have injective : Function.Injective σ := by
    intro x y hxy
    dsimp only [σ] at hxy
    split_ifs at hxy <;> omega
  let values : ℕ → PAM M := fun y =>
    if h : n ≤ y ∧ y < n + k then ps ⟨y - n, by omega⟩ else 0
  refine ⟨PAFormula.rename σ (bfToPA φ), values, fun xs => ?_⟩
  rw [PAFormula.holdsIn_rename injective]
  refine (holdsIn_bfToPA φ (paEnv values xs ∘ σ) (Fin.append ps xs) ?_).trans (hφ xs).symm
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Function.comp_apply, Fin.val_castAdd, Fin.append_left]
    rw [show σ j.val = j.val + n from ite_eq_left j.isLt]
    rw [paEnv_ge _ _ (by omega : ¬ j.val + n < n)]
    dsimp only [values]
    rw [dite_eq_left (show n ≤ j.val + n ∧ j.val + n < n + k from ⟨by omega, by omega⟩)]
    congr 1
    apply Fin.ext
    exact Nat.add_sub_cancel j.val n
  · simp only [Function.comp_apply, Fin.val_natAdd, Fin.append_right]
    have move : σ (k + j.val) = j.val := by
      dsimp only [σ]
      rw [ite_eq_right (by omega : ¬ k + j.val < k), ite_eq_left (by omega : k + j.val < k + n)]
      omega
    rw [move, paEnv_lt _ _ j.isLt]

/-- Named and finite-parameter syntax express the same predicates. -/
theorem paDefN_iff_finite {n : ℕ} {P : (Fin n → PAM M) → Prop} :
    PADefN n P ↔ FiniteDefinable L_arith (PAM M) P := ⟨PADefN.toFinite, PADefN.ofFinite⟩

theorem PAFunN.toFinite {n : ℕ} {f : (Fin n → PAM M) → PAM M} (h : PAFunN n f) :
    FiniteDefinableFunction L_arith (PAM M) f :=
  FiniteDefinable.equiv (fun _ => eq_comm) (PADefN.toFinite h)

theorem PAFunN.ofFinite {n : ℕ} {f : (Fin n → PAM M) → PAM M}
    (h : FiniteDefinableFunction L_arith (PAM M) f) : PAFunN n f :=
  PADefN.ofFinite (FiniteDefinable.equiv (fun _ => eq_comm) h)

/-- Reindex, duplicate or discard any finite family of arguments. -/
theorem paDef_reindex {n m : ℕ} {P : (Fin n → PAM M) → Prop} (h : PADefN n P)
    (σ : Fin n → Fin m) : PADefN m (fun xs => P (xs ∘ σ)) :=
  .ofFinite (h.toFinite.reindex σ)

/-- Composition is independent of both source and target arities. -/
theorem paDef_app {n m : ℕ} {P : (Fin m → PAM M) → Prop} (h : PADefN m P)
    {fs : Fin m → (Fin n → PAM M) → PAM M} (defined : ∀ i, PAFunN n (fs i)) :
    PADefN n (fun xs => P (fun i => fs i xs)) :=
  .ofFinite (h.toFinite.app (fun i => (defined i).toFinite))

theorem paFun_app {n m : ℕ} {f : (Fin m → PAM M) → PAM M} (h : PAFunN m f)
    {gs : Fin m → (Fin n → PAM M) → PAM M} (defined : ∀ i, PAFunN n (gs i)) :
    PAFunN n (fun xs => f (fun i => gs i xs)) :=
  .ofFinite (h.toFinite.app (fun i => (defined i).toFinite))

theorem paFun_apply_binary {k : ℕ} {g : PAM M → PAM M → PAM M}
    (hg : PAFunN 2 (fun ys => g (ys 0) (ys 1)))
    {f₁ f₂ : (Fin k → PAM M) → PAM M}
    (hf₁ : PAFunN k f₁) (hf₂ : PAFunN k f₂) :
    PAFunN k (fun xs => g (f₁ xs) (f₂ xs)) :=
  paFun_app (gs := ![f₁, f₂]) hg
    (Fin.cases hf₁ (fun i => Fin.cases hf₂ (fun j => nomatch j) i))

theorem paDef_not {k : ℕ} {P : (Fin k → PAM M) → Prop} (h : PADefN k P) :
    PADefN k (fun xs => ¬ P xs) := .ofFinite h.toFinite.not

theorem paDef_and {k : ℕ} {P Q : (Fin k → PAM M) → Prop} (hp : PADefN k P) (hq : PADefN k Q) :
    PADefN k (fun xs => P xs ∧ Q xs) := .ofFinite (hp.toFinite.and hq.toFinite)

theorem paDef_or {k : ℕ} {P Q : (Fin k → PAM M) → Prop} (hp : PADefN k P) (hq : PADefN k Q) :
    PADefN k (fun xs => P xs ∨ Q xs) := .ofFinite (hp.toFinite.or hq.toFinite)

theorem paDef_imp {k : ℕ} {P Q : (Fin k → PAM M) → Prop} (hp : PADefN k P) (hq : PADefN k Q) :
    PADefN k (fun xs => P xs → Q xs) := .ofFinite (hp.toFinite.imp hq.toFinite)

theorem paDef_iff {k : ℕ} {P Q : (Fin k → PAM M) → Prop}
    (hp : PADefN k P) (hq : PADefN k Q) : PADefN k (fun xs => P xs ↔ Q xs) :=
  paDefN_congr (fun _ => iff_iff_implies_and_implies.symm)
    (paDef_and (paDef_imp hp hq) (paDef_imp hq hp))

theorem paDef_ex {k : ℕ} {P : (Fin (k + 1) → PAM M) → Prop} (h : PADefN (k + 1) P) :
    PADefN k (fun xs => ∃ a, P (Fin.snoc xs a)) :=
  .ofFinite (FiniteDefinable.ex (R := fun xs a => P (Fin.snoc xs a))
    (by simpa only [Fin.snoc_init_self] using h.toFinite))

theorem paDef_all {k : ℕ} {P : (Fin (k + 1) → PAM M) → Prop} (h : PADefN (k + 1) P) :
    PADefN k (fun xs => ∀ a, P (Fin.snoc xs a)) :=
  .ofFinite (FiniteDefinable.all (R := fun xs a => P (Fin.snoc xs a))
    (by simpa only [Fin.snoc_init_self] using h.toFinite))

theorem paDef_weaken {k : ℕ} {P : (Fin k → PAM M) → Prop} (h : PADefN k P) :
    PADefN (k + 1) (fun xs => P (Fin.init xs)) := paDef_reindex h Fin.castSucc

theorem paFun_weaken {k : ℕ} {f : (Fin k → PAM M) → PAM M} (h : PAFunN k f) :
    PAFunN (k + 1) (fun xs => f (Fin.init xs)) := .ofFinite (h.toFinite.reindex Fin.castSucc)

theorem paFun_proj {k : ℕ} (i : Fin k) : PAFunN k (fun xs : Fin k → PAM M => xs i) :=
  .ofFinite (.proj i)

theorem paFun_const {k : ℕ} (c : PAM M) : PAFunN k (fun _ : Fin k → PAM M => c) :=
  .ofFinite (.const c)

theorem paDef_eq {k : ℕ} {f g : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) (hg : PAFunN k g) :
    PADefN k (fun xs => f xs = g xs) := .ofFinite (hf.toFinite.eq hg.toFinite)

/-- Instantiate the last free slot with a definable function. -/
theorem paDef_subst_last {k : ℕ} {f : (Fin k → PAM M) → PAM M}
    {P : (Fin (k + 1) → PAM M) → Prop} (hf : PAFunN k f) (hP : PADefN (k + 1) P) :
    PADefN k (fun xs => P (Fin.snoc xs (f xs))) := by
  have h := paDef_ex (paDef_and hf hP)
  apply paDefN_congr _ h
  intro xs
  simp only [Fin.snoc_last, Fin.init_snoc, exists_eq_left]

theorem paDef_le {k : ℕ} {f g : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) (hg : PAFunN k g) :
    PADefN k (fun xs => f xs ≤ g xs) := .ofFinite (definable_le.app₂ hf.toFinite hg.toFinite)

theorem paFun_add {k : ℕ} {f g : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) (hg : PAFunN k g) :
    PAFunN k (fun xs => f xs + g xs) := .ofFinite (definable_add.app₂ hf.toFinite hg.toFinite)

theorem paFun_mul {k : ℕ} {f g : (Fin k → PAM M) → PAM M} (hf : PAFunN k f) (hg : PAFunN k g) :
    PAFunN k (fun xs => f xs * g xs) := .ofFinite (definable_mul.app₂ hf.toFinite hg.toFinite)

end OpenTuring.ClassicalProof.Arithmetic.PAM
