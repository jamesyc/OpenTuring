module
public import Foundation.FirstOrder.SetTheory.Basic.Model

/-! Relativization by a domain, a membership relation and an interpreted equality.
Any finite parameter context is placed after the original free-variable slots. -/
@[expose] public section
namespace OpenTuring.FirstOrder.MembershipInterpretation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- The element arguments precede the parameter arguments. Interpreted equality
may identify distinct ambient points, so this contract also covers quotients. -/
structure Description (parameterCount : ℕ) where
  dom : Semisentence ℒₛₑₜ (parameterCount + 1)
  mem : Semisentence ℒₛₑₜ (parameterCount + 2)
  eq : Semisentence ℒₛₑₜ (parameterCount + 2)

variable {ξ : Type*}

/-- Extend a term's context by the interpretation parameters. -/
def castTerm (k : ℕ) {n : ℕ} : Semiterm ℒₛₑₜ ξ n → Semiterm ℒₛₑₜ ξ (n + k)
  | .bvar i => .bvar (i.castAdd k)
  | .fvar x => .fvar x
  | .func f _ => Empty.elim f

/-- Parameter slots follow the original term slots. -/
def parameterTerms (n k : ℕ) : Fin k → Semiterm ℒₛₑₜ ξ (n + k) :=
  fun i => .bvar (i.natAdd n)

/-- One recursive translation handles every finite parameter context. -/
def translate {k : ℕ} (D : Description k) :
    ∀ {n : ℕ}, Semiformula ℒₛₑₜ ξ n → Semiformula ℒₛₑₜ ξ (n + k)
  | _, .verum => .verum
  | _, .falsum => .falsum
  | n, .rel Language.Set.Rel.eq ts =>
    Rew.embSubsts (castTerm k (ts 0) :> castTerm k (ts 1) :> parameterTerms n k) ▹ D.eq
  | n, .rel Language.Set.Rel.mem ts =>
    Rew.embSubsts (castTerm k (ts 0) :> castTerm k (ts 1) :> parameterTerms n k) ▹ D.mem
  | n, .nrel Language.Set.Rel.eq ts =>
    ∼(Rew.embSubsts (castTerm k (ts 0) :> castTerm k (ts 1) :> parameterTerms n k) ▹ D.eq)
  | n, .nrel Language.Set.Rel.mem ts =>
    ∼(Rew.embSubsts (castTerm k (ts 0) :> castTerm k (ts 1) :> parameterTerms n k) ▹ D.mem)
  | _, .and φ ψ => translate D φ ⋏ translate D ψ
  | _, .or φ ψ => translate D φ ⋎ translate D ψ
  | n, .all φ => ∀¹ (Rew.castLE (by omega : (n + 1) + k ≤ (n + k) + 1) ▹
    ((Rew.embSubsts ((.bvar ⟨0, by omega⟩ : Semiterm ℒₛₑₜ ξ ((n + 1) + k)) :>
      parameterTerms (n + 1) k) ▹ D.dom) 🡒 translate D φ))
  | n, .exs φ => ∃¹ (Rew.castLE (by omega : (n + 1) + k ≤ (n + k) + 1) ▹
    ((Rew.embSubsts ((.bvar ⟨0, by omega⟩ : Semiterm ℒₛₑₜ ξ ((n + 1) + k)) :>
      parameterTerms (n + 1) k) ▹ D.dom) ⋏ translate D φ))

section Semantics
variable {M N : Type*} [SetStructure M] [SetStructure N]

/-- The interpreted domain covers the target structure and its membership
and equality formulas read the target relations. Injectivity of `π` is not required. -/
structure Semantics {k : ℕ} (D : Description k) (parameters : Fin k → M) (π : M → N) : Prop where
  surj : ∀ y : N, ∃ x, M ⊧/(x :> parameters) D.dom ∧ π x = y
  mem : ∀ x y, M ⊧/(x :> parameters) D.dom → M ⊧/(y :> parameters) D.dom →
    (M ⊧/(x :> y :> parameters) D.mem ↔ π x ∈ π y)
  eq : ∀ x y, M ⊧/(x :> parameters) D.dom → M ⊧/(y :> parameters) D.dom →
    (M ⊧/(x :> y :> parameters) D.eq ↔ π x = π y)

omit [SetStructure M] [SetStructure N] in
lemma comp_cons' {n : ℕ} (π : M → N) (x : M) (b : Fin n → M) :
    π ∘ (x :> b) = π x :> (π ∘ b) := by
  funext i; cases i using Fin.cases <;> rfl

lemma val_comp {n : ℕ} (π : M → N) (b : Fin n → M) (f : ξ → M) (t : Semiterm ℒₛₑₜ ξ n) :
    π (t.val b f) = t.val (π ∘ b) (π ∘ f) := by
  cases t with
  | bvar i => rfl
  | fvar x => rfl
  | func g _ => exact Empty.elim g

lemma val_dom {n : ℕ} {P : M → Prop} {b : Fin n → M} {f : ξ → M}
    (hb : ∀ i, P (b i)) (hf : ∀ x, P (f x)) (t : Semiterm ℒₛₑₜ ξ n) : P (t.val b f) := by
  cases t with
  | bvar i => exact hb i
  | fvar x => exact hf x
  | func g _ => exact Empty.elim g

lemma castTerm_val {n k : ℕ} (b : Fin n → M) (parameters : Fin k → M) (f : ξ → M)
    (t : Semiterm ℒₛₑₜ ξ n) : (castTerm k t).val (Fin.append b parameters) f = t.val b f := by
  cases t with
  | bvar i => simp [castTerm]
  | fvar x => rfl
  | func g _ => exact Empty.elim g

lemma parameterTerms_val {n k : ℕ} (b : Fin n → M) (parameters : Fin k → M) (f : ξ → M) :
    Semiterm.val (Fin.append b parameters) f ∘ parameterTerms n k = parameters := by
  funext i
  simp [parameterTerms]

omit [SetStructure M] in
lemma bind_values {n k : ℕ} (x : M) (b : Fin n → M) (parameters : Fin k → M) :
    (fun i : Fin ((n + 1) + k) => (x :> Fin.append b parameters)
      (i.castLE (by omega : (n + 1) + k ≤ (n + k) + 1))) = Fin.append (x :> b) parameters := by
  have as_cons {m : ℕ} (a : M) (v : Fin m → M) : (a :> v) = Fin.cons a v := by
    funext i
    cases i using Fin.cases <;> simp
  simp_rw [as_cons]
  rw [Fin.append_cons]
  rfl

omit [SetStructure M] in
lemma append_zero {n k : ℕ} (x : M) (b : Fin n → M) (parameters : Fin k → M) :
    Fin.append (x :> b) parameters ⟨0, by omega⟩ = x := by
  change Fin.append (x :> b) parameters ((0 : Fin (n + 1)).castAdd k) = x
  simp

/-- Relativization preserves truth for arbitrary finite parameter contexts,
including interpretations whose equality is a nontrivial quotient relation. -/
theorem eval_translate {k : ℕ} {D : Description k} {parameters : Fin k → M} {π : M → N}
    (h : Semantics D parameters π) {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ n)
    (b : Fin n → M) (f : ξ → M)
    (hb : ∀ i, M ⊧/(b i :> parameters) D.dom) (hf : ∀ x, M ⊧/(f x :> parameters) D.dom) :
    (translate D φ).Eval (Fin.append b parameters) f ↔ φ.Eval (π ∘ b) (π ∘ f) := by
  have hv : ∀ {n} {b : Fin n → M} (_ : ∀ i, M ⊧/(b i :> parameters) D.dom)
      (t : Semiterm ℒₛₑₜ ξ n), M ⊧/(t.val b f :> parameters) D.dom :=
    fun hb t => val_dom (P := fun x => M ⊧/(x :> parameters) D.dom) hb hf t
  have cons_dom : ∀ {n} {b : Fin n → M} (x : M), M ⊧/(x :> parameters) D.dom →
      (∀ i, M ⊧/(b i :> parameters) D.dom) → ∀ i, M ⊧/((x :> b) i :> parameters) D.dom :=
    fun x hx hb i => by
      cases i using Fin.cases
      · exact hx
      · exact hb _
  induction φ using Semiformula.rec' with
  | hverum => exact Iff.rfl
  | hfalsum => exact Iff.rfl
  | hrel r ts =>
    cases r with
    | eq =>
      simp only [translate, Semiformula.eval_embSubsts, Matrix.comp_vecCons'', castTerm_val, parameterTerms_val]
      change _ ↔ (ts 0).val (π ∘ b) (π ∘ f) = (ts 1).val (π ∘ b) (π ∘ f)
      rw [← val_comp, ← val_comp]
      exact h.eq _ _ (hv hb (ts 0)) (hv hb (ts 1))
    | mem =>
      simp only [translate, Semiformula.eval_embSubsts, Matrix.comp_vecCons'', castTerm_val, parameterTerms_val]
      change _ ↔ (ts 0).val (π ∘ b) (π ∘ f) ∈ (ts 1).val (π ∘ b) (π ∘ f)
      rw [← val_comp, ← val_comp]
      exact h.mem _ _ (hv hb (ts 0)) (hv hb (ts 1))
  | hnrel r ts =>
    cases r with
    | eq =>
      simp only [translate, LogicalConnective.HomClass.map_neg, Semiformula.eval_embSubsts,
        Matrix.comp_vecCons'', castTerm_val, parameterTerms_val]
      change ¬_ ↔ ¬(ts 0).val (π ∘ b) (π ∘ f) = (ts 1).val (π ∘ b) (π ∘ f)
      rw [← val_comp, ← val_comp]
      exact not_congr (h.eq _ _ (hv hb (ts 0)) (hv hb (ts 1)))
    | mem =>
      simp only [translate, LogicalConnective.HomClass.map_neg, Semiformula.eval_embSubsts,
        Matrix.comp_vecCons'', castTerm_val, parameterTerms_val]
      change ¬_ ↔ ¬(ts 0).val (π ∘ b) (π ∘ f) ∈ (ts 1).val (π ∘ b) (π ∘ f)
      rw [← val_comp, ← val_comp]
      exact not_congr (h.mem _ _ (hv hb (ts 0)) (hv hb (ts 1)))
  | hand φ ψ ihφ ihψ =>
    simp only [translate, LogicalConnective.HomClass.map_and]
    exact and_congr (ihφ b hb) (ihψ b hb)
  | hor φ ψ ihφ ihψ =>
    simp only [translate, LogicalConnective.HomClass.map_or]
    exact or_congr (ihφ b hb) (ihψ b hb)
  | hall φ ih =>
    simp only [translate, Semiformula.eval_all, Semiformula.eval_castLE, bind_values,
      LogicalConnective.HomClass.map_imply, Semiformula.eval_embSubsts,
      Matrix.comp_vecCons'', parameterTerms_val, Semiterm.val_bvar, append_zero]
    constructor
    · intro H X
      obtain ⟨x, hx, rfl⟩ := h.surj X
      rw [← comp_cons']
      exact (ih (x :> b) (cons_dom x hx hb)).mp (H x hx)
    · intro H x hx
      refine (ih (x :> b) (cons_dom x hx hb)).mpr ?_
      rw [comp_cons']
      exact H (π x)
  | hexs φ ih =>
    simp only [translate, Semiformula.eval_ex, Semiformula.eval_castLE, bind_values,
      LogicalConnective.HomClass.map_and, Semiformula.eval_embSubsts,
      Matrix.comp_vecCons'', parameterTerms_val, Semiterm.val_bvar, append_zero]
    constructor
    · rintro ⟨x, hx, H⟩
      exact ⟨π x, by rw [← comp_cons']; exact (ih (x :> b) (cons_dom x hx hb)).mp H⟩
    · rintro ⟨X, H⟩
      obtain ⟨x, hx, rfl⟩ := h.surj X
      exact ⟨x, hx, (ih (x :> b) (cons_dom x hx hb)).mpr (by rw [comp_cons']; exact H)⟩

/-- No-parameter evaluation uses the original assignment without an empty append. -/
theorem eval_translate_noParameters {D : Description 0} {π : M → N}
    (h : Semantics D ![] π) {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ n)
    (b : Fin n → M) (f : ξ → M)
    (hb : ∀ i, M ⊧/![b i] D.dom) (hf : ∀ x, M ⊧/![f x] D.dom) :
    (translate D φ).Eval b f ↔ φ.Eval (π ∘ b) (π ∘ f) := by
  have empty : (![] : Fin 0 → M) = Fin.elim0 := funext (fun i => Fin.elim0 i)
  simpa [empty] using eval_translate h φ b f hb hf

/-- The one-parameter reading uses the familiar final-slot assignment. -/
theorem eval_translate_oneParameter {D : Description 1} {e : M} {π : M → N}
    (h : Semantics D ![e] π) {n : ℕ} (φ : Semiformula ℒₛₑₜ ξ n)
    (b : Fin n → M) (f : ξ → M)
    (hb : ∀ i, M ⊧/![b i, e] D.dom) (hf : ∀ x, M ⊧/![f x, e] D.dom) :
    (translate D φ).Eval (Fin.snoc b e) f ↔ φ.Eval (π ∘ b) (π ∘ f) := by
  simpa only [Fin.append_right_eq_snoc, Matrix.cons_val_zero] using eval_translate h φ b f hb hf

end Semantics
end OpenTuring.FirstOrder.MembershipInterpretation
