/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.FirstOrder.FiniteParameters

/-! Definability of arbitrary finite-arity predicates and function graphs with finite parameters. -/

@[expose] public section
namespace OpenTuring.FirstOrder
open _root_.FirstOrder _root_.FirstOrder.Language

/-- A finite-arity predicate defined by one formula and a finite tuple of parameters. -/
def FiniteDefinable (L : Language) (A : Type*) [L.Structure A] {n : ℕ}
    (P : (Fin n → A) → Prop) : Prop :=
  ∃ (k : ℕ) (ps : Fin k → A) (φ : L.BoundedFormula Empty (k + n)),
    ∀ xs, P xs ↔ φ.Realize default (Fin.append ps xs)

/-- A finite-arity function whose graph is definable with finite parameters.
The output occupies the final variable. -/
def FiniteDefinableFunction (L : Language) (A : Type*) [L.Structure A] {n : ℕ}
    (f : (Fin n → A) → A) : Prop :=
  FiniteDefinable L A (fun xs : Fin (n + 1) → A => f (Fin.init xs) = xs (Fin.last n))

namespace FiniteDefinable
variable {L : Language} {A : Type*} [L.Structure A] {n m : ℕ}

theorem const (P : Prop) : FiniteDefinable L A (fun _ : Fin n → A => P) := by
  by_cases hP : P
  · exact ⟨0, Fin.elim0, (⊥ : L.BoundedFormula Empty (0 + n)).not, fun _ => by simp [hP]⟩
  · exact ⟨0, Fin.elim0, ⊥, fun _ => by simp [hP]⟩

theorem equiv {P Q : (Fin n → A) → Prop} (h : ∀ xs, P xs ↔ Q xs)
    (hQ : FiniteDefinable L A Q) : FiniteDefinable L A P := by
  obtain ⟨k, ps, φ, hφ⟩ := hQ
  exact ⟨k, ps, φ, fun xs => (h xs).trans (hφ xs)⟩

theorem not {P : (Fin n → A) → Prop} (hP : FiniteDefinable L A P) :
    FiniteDefinable L A (fun xs => ¬ P xs) := by
  obtain ⟨k, ps, φ, hφ⟩ := hP
  exact ⟨k, ps, φ.not, fun xs => by simp [hφ xs]⟩

private def leftIdx (k₁ k₂ n : ℕ) : Fin (k₁ + n) → Fin (k₁ + k₂ + n) :=
  Fin.addCases (fun i => (i.castAdd k₂).castAdd n) (fun i => i.natAdd (k₁ + k₂))

private def rightIdx (k₁ k₂ n : ℕ) : Fin (k₂ + n) → Fin (k₁ + k₂ + n) :=
  Fin.addCases (fun i => (i.natAdd k₁).castAdd n) (fun i => i.natAdd (k₁ + k₂))

private theorem append_leftIdx {k₁ k₂ : ℕ} (ps₁ : Fin k₁ → A) (ps₂ : Fin k₂ → A)
    (xs : Fin n → A) :
    Fin.append (Fin.append ps₁ ps₂) xs ∘ leftIdx k₁ k₂ n = Fin.append ps₁ xs := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [leftIdx]

private theorem append_rightIdx {k₁ k₂ : ℕ} (ps₁ : Fin k₁ → A) (ps₂ : Fin k₂ → A)
    (xs : Fin n → A) :
    Fin.append (Fin.append ps₁ ps₂) xs ∘ rightIdx k₁ k₂ n = Fin.append ps₂ xs := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [rightIdx]

theorem and {P Q : (Fin n → A) → Prop} (hP : FiniteDefinable L A P)
    (hQ : FiniteDefinable L A Q) : FiniteDefinable L A (fun xs => P xs ∧ Q xs) := by
  obtain ⟨k₁, ps₁, φ₁, hφ₁⟩ := hP
  obtain ⟨k₂, ps₂, φ₂, hφ₂⟩ := hQ
  refine ⟨k₁ + k₂, Fin.append ps₁ ps₂,
    reindex (leftIdx k₁ k₂ n) φ₁ ⊓ reindex (rightIdx k₁ k₂ n) φ₂, fun xs => ?_⟩
  simp only [BoundedFormula.realize_inf, realize_reindex, append_leftIdx, append_rightIdx,
    hφ₁ xs, hφ₂ xs]

theorem or {P Q : (Fin n → A) → Prop} (hP : FiniteDefinable L A P)
    (hQ : FiniteDefinable L A Q) : FiniteDefinable L A (fun xs => P xs ∨ Q xs) :=
  equiv (fun _ => by tauto) (hP.not.and hQ.not).not

theorem imp {P Q : (Fin n → A) → Prop} (hP : FiniteDefinable L A P)
    (hQ : FiniteDefinable L A Q) : FiniteDefinable L A (fun xs => P xs → Q xs) :=
  equiv (fun _ => by tauto) (hP.not.or hQ)

/-- Reindex, duplicate, or discard arguments without altering the parameter tuple. -/
theorem reindex (σ : Fin n → Fin m) {P : (Fin n → A) → Prop}
    (hP : FiniteDefinable L A P) : FiniteDefinable L A (fun xs => P (xs ∘ σ)) := by
  obtain ⟨k, ps, φ, hφ⟩ := hP
  let idx : Fin (k + n) → Fin (k + m) :=
    Fin.addCases (fun i => i.castAdd m) (fun i => (σ i).natAdd k)
  refine ⟨k, ps, OpenTuring.FirstOrder.reindex idx φ, fun xs => ?_⟩
  rw [realize_reindex]
  have heq : Fin.append ps xs ∘ idx = Fin.append ps (xs ∘ σ) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [idx]
  rw [heq, ← hφ]

theorem ex {R : (Fin n → A) → A → Prop}
    (hR : FiniteDefinable L A (fun ys => R (Fin.init ys) (ys (Fin.last n)))) :
    FiniteDefinable L A (fun xs => ∃ y, R xs y) := by
  obtain ⟨k, ps, φ, hφ⟩ := hR
  refine ⟨k, ps, φ.ex, fun xs => ?_⟩
  simp only [BoundedFormula.realize_ex]
  exact exists_congr fun y => by simpa only [Fin.init_snoc, Fin.snoc_last, Fin.append_snoc] using hφ (Fin.snoc xs y)

theorem all {R : (Fin n → A) → A → Prop}
    (hR : FiniteDefinable L A (fun ys => R (Fin.init ys) (ys (Fin.last n)))) :
    FiniteDefinable L A (fun xs => ∀ y, R xs y) := by
  obtain ⟨k, ps, φ, hφ⟩ := hR
  refine ⟨k, ps, φ.all, fun xs => ?_⟩
  simp only [BoundedFormula.realize_all]
  exact forall_congr' fun y => by simpa only [Fin.init_snoc, Fin.snoc_last, Fin.append_snoc] using hφ (Fin.snoc xs y)

/-- Quantify a finite tuple of object-language variables. -/
theorem exists_tuple (m : ℕ) {P : (Fin (n + m) → A) → Prop}
    (hP : FiniteDefinable L A P) :
    FiniteDefinable L A (fun xs => ∃ ys : Fin m → A, P (Fin.append xs ys)) := by
  induction m with
  | zero =>
    refine equiv (fun xs => ?_) hP
    constructor
    · rintro ⟨ys, h⟩
      have : ys = Fin.elim0 := Subsingleton.elim _ _
      simpa [this] using h
    · intro h; exact ⟨Fin.elim0, by simpa using h⟩
  | succ m ih =>
    have hex : FiniteDefinable L A (fun xs : Fin (n + m) → A => ∃ y, P (Fin.snoc xs y)) :=
      FiniteDefinable.ex (R := fun xs y => P (Fin.snoc xs y)) (by simpa only [Fin.snoc_init_self] using hP)
    have hd := ih hex
    refine equiv (fun xs => ?_) hd
    constructor
    · rintro ⟨ys, h⟩
      exact ⟨Fin.init ys, ys (Fin.last m), by simpa only [← Fin.append_snoc, Fin.snoc_init_self] using h⟩
    · rintro ⟨ys, y, h⟩
      exact ⟨Fin.snoc ys y, by simpa only [Fin.append_snoc] using h⟩

/-- Finite conjunctions share the same arity-indexed closure proof. -/
theorem all_fin {k : ℕ} {P : Fin k → (Fin n → A) → Prop}
    (hP : ∀ i, FiniteDefinable L A (P i)) : FiniteDefinable L A (fun xs => ∀ i, P i xs) := by
  induction k with
  | zero => exact equiv (fun _ => by simp) (const True)
  | succ k ih =>
    exact equiv (fun _ => Fin.forall_fin_succ) ((hP 0).and (ih (fun i => hP i.succ)))

/-- Equality of selected arguments is available in every first-order language. -/
theorem eq (i j : Fin n) : FiniteDefinable L A (fun xs => xs i = xs j) :=
  ⟨0, Fin.elim0, .equal (.var (.inr (i.natAdd 0))) (.var (.inr (j.natAdd 0))),
    fun xs => by simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr, Fin.append_right]⟩

/-- Substitute an arbitrary finite family of definable functions into a predicate. -/
theorem app {P : (Fin m → A) → Prop} (hP : FiniteDefinable L A P)
    {fs : Fin m → (Fin n → A) → A} (hfs : ∀ i, FiniteDefinableFunction L A (fs i)) :
    FiniteDefinable L A (fun xs => P (fun i => fs i xs)) := by
  let idx (j : Fin m) : Fin (n + 1) → Fin (n + m) :=
    Fin.lastCases (j.natAdd n) (fun i => i.castAdd m)
  have graphs : FiniteDefinable L A (fun env : Fin (n + m) → A =>
      ∀ j, fs j (fun i => env (i.castAdd m)) = env (j.natAdd n)) := by
    apply equiv _ (all_fin (fun j => FiniteDefinable.reindex (idx j) (hfs j)))
    intro env
    simp only [idx, Fin.init_def, Function.comp_apply,
      Fin.lastCases_last, Fin.lastCases_castSucc]
  have body := graphs.and (hP.reindex (Fin.natAdd n))
  apply equiv _ (body.exists_tuple m)
  intro xs
  simp only [Fin.append_left, Fin.append_right, Function.comp_def]
  constructor
  · intro h; exact ⟨fun j => fs j xs, fun _ => rfl, h⟩
  · rintro ⟨ys, heq, h⟩
    have : (fun j => fs j xs) = ys := funext heq
    rwa [this]

/-- Pointwise application of a unary predicate to a definable function of any arity. -/
theorem comp {P : A → Prop} (hP : FiniteDefinable L A (fun ys : Fin 1 → A => P (ys 0)))
    {f : (Fin n → A) → A} (hf : FiniteDefinableFunction L A f) :
    FiniteDefinable L A (fun xs => P (f xs)) :=
  hP.app (fs := ![f]) (Fin.cases hf (fun i => i.elim0))

/-- Pointwise application of a binary predicate; the source arity is unrestricted. -/
theorem app₂ {P : A → A → Prop} (hP : FiniteDefinable L A (fun ys : Fin 2 → A => P (ys 0) (ys 1)))
    {f g : (Fin n → A) → A} (hf : FiniteDefinableFunction L A f)
    (hg : FiniteDefinableFunction L A g) :
    FiniteDefinable L A (fun xs => P (f xs) (g xs)) :=
  hP.app (fs := ![f, g]) (Fin.cases hf (Fin.cases hg (fun i => i.elim0)))

end FiniteDefinable
namespace FiniteDefinableFunction
variable {L : Language} {A : Type*} [L.Structure A] {n m : ℕ}

theorem proj (i : Fin n) : FiniteDefinableFunction L A (fun xs => xs i) :=
  FiniteDefinable.eq i.castSucc (Fin.last n)

theorem const (c : A) : FiniteDefinableFunction L A (fun _ : Fin n → A => c) :=
  ⟨1, ![c], .equal (.var (.inr ((0 : Fin 1).castAdd (n + 1))))
      (.var (.inr ((Fin.last n).natAdd 1))), fun xs => by simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr, Fin.append_left, Fin.append_right, Matrix.cons_val_zero]⟩

theorem reindex (σ : Fin n → Fin m) {f : (Fin n → A) → A}
    (hf : FiniteDefinableFunction L A f) : FiniteDefinableFunction L A (fun xs => f (xs ∘ σ)) := by
  apply FiniteDefinable.equiv _
    (FiniteDefinable.reindex (Fin.lastCases (Fin.last m) (fun i => (σ i).castSucc)) hf)
  intro xs
  simp only [Fin.init_def, Function.comp_apply,
    Fin.lastCases_castSucc, Fin.lastCases_last]
  rfl

/-- Compose functions of any finite source and target arities. -/
theorem app {f : (Fin m → A) → A} (hf : FiniteDefinableFunction L A f)
    {gs : Fin m → (Fin n → A) → A} (hgs : ∀ i, FiniteDefinableFunction L A (gs i)) :
    FiniteDefinableFunction L A (fun xs => f (fun i => gs i xs)) := by
  let gs' : Fin (m + 1) → (Fin (n + 1) → A) → A :=
    Fin.snoc (fun i xs => gs i (Fin.init xs)) (fun xs => xs (Fin.last n))
  have defined : ∀ i, FiniteDefinableFunction L A (gs' i) := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa [gs'] using proj (L := L) (A := A) (Fin.last n)
    · simpa [gs', Fin.init_def, Function.comp_def] using (hgs j).reindex Fin.castSucc
  apply FiniteDefinable.equiv _ (FiniteDefinable.app hf defined)
  intro xs
  simp only [gs', Fin.init_def, Fin.snoc_castSucc, Fin.snoc_last]

/-- Compose a unary function with a definable function of any arity. -/
theorem comp {f : A → A} (hf : FiniteDefinableFunction L A (fun ys : Fin 1 → A => f (ys 0)))
    {g : (Fin n → A) → A} (hg : FiniteDefinableFunction L A g) :
    FiniteDefinableFunction L A (fun xs => f (g xs)) :=
  hf.app (gs := ![g]) (Fin.cases hg (fun i => i.elim0))

/-- Pointwise binary application with unrestricted source arity. -/
theorem app₂ {f : A → A → A} (hf : FiniteDefinableFunction L A (fun ys : Fin 2 → A => f (ys 0) (ys 1)))
    {g h : (Fin n → A) → A} (hg : FiniteDefinableFunction L A g)
    (hh : FiniteDefinableFunction L A h) :
    FiniteDefinableFunction L A (fun xs => f (g xs) (h xs)) :=
  hf.app (gs := ![g, h]) (Fin.cases hg (Fin.cases hh (fun i => i.elim0)))

/-- Equality of two definable functions has the same unrestricted source arity. -/
theorem eq {f g : (Fin n → A) → A} (hf : FiniteDefinableFunction L A f)
    (hg : FiniteDefinableFunction L A g) : FiniteDefinable L A (fun xs => f xs = g xs) :=
  (FiniteDefinable.eq 0 1).app₂ hf hg

end FiniteDefinableFunction
end OpenTuring.FirstOrder
