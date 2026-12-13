module

public import OpenTuring.Arithmetic.Interpretation.OrdinarySyntax
public import Foundation.FirstOrder.Arithmetic.Basic.Model

/-! Evaluation of the marker translation on a definable subdomain. -/

@[expose] public section

namespace OpenTuring.Arithmetic.Interpretation

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {Target : Language}

/-- The domain selected by the template at the specified marker. -/
abbrev DomainAt (ι : Interp Target) {W : Type*} [Tarski.Structure Target W] (e : W) :=
  { x : W // W ⊧/![e, x] ι.dom }

/-- An ambient candidate realizes a projected value only if it lies in the
interpreted domain. -/
def Represents {ι : Interp Target} {W A : Type*} [Tarski.Structure Target W] {e : W}
    (pr : DomainAt ι e → A) (candidate : W) (value : A) : Prop :=
  ∃ x : DomainAt ι e, x.val = candidate ∧ pr x = value

/-- A marker-specific reading of arithmetic. Graphs with valid inputs realize
their specified outputs and admit only witnesses in the domain. The marker
itself need not lie in the domain. -/
structure DomainReads (ι : Interp Target) {W A : Type*}
    [Tarski.Structure Target W] [ORingStructure A] (e : W)
    (pr : DomainAt ι e → A) : Prop where
  surj : Function.Surjective pr
  eq : ∀ (y : W) (x : DomainAt ι e), W ⊧/![e, y, x.val] ι.eq ↔ Represents pr y (pr x)
  lt : ∀ x y : DomainAt ι e, W ⊧/![e, x.val, y.val] ι.lt ↔ pr x < pr y
  zero : ∀ y, W ⊧/![e, y] ι.zero ↔ Represents pr y 0
  one : ∀ y, W ⊧/![e, y] ι.one ↔ Represents pr y 1
  add : ∀ (x y : DomainAt ι e) (out : W),
    W ⊧/![e, x.val, y.val, out] ι.add ↔ Represents pr out (pr x + pr y)
  mul : ∀ (x y : DomainAt ι e) (out : W),
    W ⊧/![e, x.val, y.val, out] ι.mul ↔ Represents pr out (pr x * pr y)

variable {ι : Interp Target}
variable {W A : Type*} [Tarski.Structure Target W] [ORingStructure A]
variable {e : W} {pr : DomainAt ι e → A}

omit [ORingStructure A] in
@[simp] theorem represents_val (x : DomainAt ι e) (a : A) :
    Represents pr x.val a ↔ pr x = a :=
  ⟨by
    rintro ⟨y, eq, hy⟩
    exact (Subtype.ext eq : y = x) ▸ hy,
    fun h => ⟨x, rfl, h⟩⟩

namespace DomainReads

/-- A faithful reading identifies the interpreted domain with the arithmetic carrier. -/
noncomputable def faithfulEquiv (h : DomainReads ι e pr) (injective : Function.Injective pr) :
    DomainAt ι e ≃ A :=
  Equiv.ofBijective pr ⟨injective, h.surj⟩

@[simp] theorem faithfulEquiv_apply (h : DomainReads ι e pr)
    (injective : Function.Injective pr) (x : DomainAt ι e) :
    h.faithfulEquiv injective x = pr x := rfl

omit [ORingStructure A] in
/-- In the faithful case equality of represented values is equality in the subtype. -/
theorem faithful_represents (injective : Function.Injective pr) (out : W) (x : DomainAt ι e) :
    Represents pr out (pr x) ↔ out = x.val := by
  constructor
  · rintro ⟨w, rfl, h⟩
    rw [injective h]
  · rintro rfl
    exact ⟨x, rfl, rfl⟩

/-- Restrict a faithful graph to the subtype to recover the unique-output condition
used by direct interpretations. The ambient graph equivalence retains the output guard. -/
theorem faithful_existsUnique (h : DomainReads ι e pr) (injective : Function.Injective pr)
    (value : A) (graph : W → Prop) (exactGraph : ∀ out, graph out ↔ Represents pr out value) :
    ∃! x : DomainAt ι e, graph x.val := by
  obtain ⟨x, hx⟩ := h.surj value
  refine ⟨x, (exactGraph _).mpr ((represents_val _ _).mpr hx), ?_⟩
  intro y hy
  exact injective (((represents_val _ _).mp ((exactGraph _).mp hy)).trans hx.symm)

/-- A supplied setoid gives the quotient reading when it agrees exactly with the projection's kernel. -/
noncomputable def quotientEquiv (h : DomainReads ι e pr) (s : Setoid (DomainAt ι e))
    (kernel : ∀ x y, s.r x y ↔ pr x = pr y) : Quotient s ≃ A :=
  Equiv.ofBijective (Quotient.lift pr (fun x y hxy => (kernel x y).mp hxy)) ⟨by
    intro x y
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    exact fun e => Quotient.sound ((kernel _ _).mpr e)
  , fun a => by
    obtain ⟨x, rfl⟩ := h.surj a
    exact ⟨Quotient.mk s x, rfl⟩⟩

@[simp] theorem quotientEquiv_mk (h : DomainReads ι e pr) (s : Setoid (DomainAt ι e))
    (kernel : ∀ x y, s.r x y ↔ pr x = pr y) (x : DomainAt ι e) :
    h.quotientEquiv s kernel (Quotient.mk s x) = pr x := rfl

omit [ORingStructure A] in
/-- Quotient equality of a candidate and a representative retains the ambient domain requirement. -/
theorem quotient_represents (s : Setoid (DomainAt ι e))
    (kernel : ∀ x y, s.r x y ↔ pr x = pr y) (out : W) (x : DomainAt ι e) :
    Represents pr out (pr x) ↔ ∃ w : DomainAt ι e, w.val = out ∧ s.r w x := by
  simp only [kernel, Represents]

end DomainReads

lemma eval_tpl {k n : ℕ} (φ : Semisentence Target k) (w : Fin k → Semiterm Target ℕ n)
    (b : Fin n → W) (f : ℕ → W) :
    (tpl φ w).Eval b f ↔ W ⊧/(fun i => (w i).val b f) φ := by
  simp [tpl, Semiformula.eval_substs, Semiformula.eval_emb]; rfl

private lemma cons_addNat {n d : ℕ} (a : W) (b : Fin (n + d) → W) (j : Fin n) :
    (a :> b) (j.addNat (d + 1)) = b (j.addNat d) := by
  have h : j.addNat (d + 1) = (j.addNat d).succ := Fin.ext (by simp [Nat.add_assoc])
  rw [h]; simp

/-- Evaluation of a reindexing vector at any binder offset. -/
lemma eval_pushV {n d : ℕ} (env : Fin (n + d) → W) (f : ℕ → W) (k : Fin (n + d)) :
    (Semiterm.val env f ∘ pushV (Target := Target) d k) =
      env k :> (fun j : Fin n => env (j.addNat d)) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [pushV]

theorem eval_Gx_onDomain (h : DomainReads ι e pr) {n : ℕ} (ε : Semiterm Target ℕ n) (t : Semiterm ℒₒᵣ ℕ n)
    (b : Fin n → DomainAt ι e) (f : ℕ → DomainAt ι e)
    (he : ε.val (Subtype.val ∘ b) (Subtype.val ∘ f) = e) (y : W) :
    (Gx ι ε t).Eval (y :> (Subtype.val ∘ b)) (Subtype.val ∘ f) ↔
      Represents pr y (t.val (pr ∘ b) (pr ∘ f)) := by
  induction t generalizing y with
  | bvar z =>
    have hv : (fun i => Semiterm.val (y :> (Subtype.val ∘ b)) (Subtype.val ∘ f) (![Rew.bShift ε, #0, #z.succ] i)) = ![e, y, (b z).val] := by
      funext i; refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0)) i <;> simp [he]
    simp only [Gx, eval_tpl, hv, h.eq]; simp [Function.comp_def]
  | fvar x =>
    have hv : (fun i => Semiterm.val (y :> (Subtype.val ∘ b)) (Subtype.val ∘ f) (![Rew.bShift ε, #0, &x] i)) = ![e, y, (f x).val] := by
      funext i; refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0)) i <;> simp [he]
    simp only [Gx, eval_tpl, hv, h.eq]; simp [Function.comp_def]
  | func g v ih =>
    cases g with
    | zero =>
      have hv : (fun i => Semiterm.val (y :> (Subtype.val ∘ b)) (Subtype.val ∘ f) (![Rew.bShift ε, #0] i)) = ![e, y] := by
        funext i; refine Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0) i <;> simp [he]
      simp only [Gx, eval_tpl, hv, h.zero]
      simp [Semiterm.val_func]; rfl
    | one =>
      have hv : (fun i => Semiterm.val (y :> (Subtype.val ∘ b)) (Subtype.val ∘ f) (![Rew.bShift ε, #0] i)) = ![e, y] := by
        funext i; refine Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0) i <;> simp [he]
      simp only [Gx, eval_tpl, hv, h.one]
      simp [Semiterm.val_func]; rfl
    | add =>
      have hv : ∀ x x₁ : W, (fun i => Semiterm.val (x₁ :> x :> y :> (Subtype.val ∘ b)) (Subtype.val ∘ f)
          (![Rew.bShift (Rew.bShift (Rew.bShift ε)), #1, #0, #2] i)) = ![e, x, x₁, y] := by
        intro x x₁; funext i
        refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0))) i <;> simp [he]
      simp only [Gx, Semiformula.eval_ex, LogicalConnective.HomClass.map_and, eval_tpl,
        Semiformula.eval_substs, eval_pushV (d := 3), cons_addNat (d := 2), cons_addNat (d := 1), cons_addNat (d := 0), Fin.addNat_zero, hv, ih, LogicalConnective.Prop.and_eq,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      change (∃ x x₁ : W, (Represents pr x ((v 0).val (pr ∘ b) (pr ∘ f)) ∧
        Represents pr x₁ ((v 1).val (pr ∘ b) (pr ∘ f))) ∧ W ⊧/![e, x, x₁, y] ι.add) ↔
        Represents pr y ((v 0).val (pr ∘ b) (pr ∘ f) + (v 1).val (pr ∘ b) (pr ∘ f))
      constructor
      · rintro ⟨_, _, ⟨⟨x, rfl, hx⟩, ⟨x₁, rfl, hx₁⟩⟩, hop⟩
        simpa only [hx, hx₁] using (h.add x x₁ y).mp hop
      · intro hy
        obtain ⟨x, hx⟩ := h.surj ((v 0).val (pr ∘ b) (pr ∘ f))
        obtain ⟨x₁, hx₁⟩ := h.surj ((v 1).val (pr ∘ b) (pr ∘ f))
        exact ⟨x.val, x₁.val, ⟨⟨x, rfl, hx⟩, ⟨x₁, rfl, hx₁⟩⟩,
          (h.add x x₁ y).mpr (by rw [hx, hx₁]; exact hy)⟩
    | mul =>
      have hv : ∀ x x₁ : W, (fun i => Semiterm.val (x₁ :> x :> y :> (Subtype.val ∘ b)) (Subtype.val ∘ f)
          (![Rew.bShift (Rew.bShift (Rew.bShift ε)), #1, #0, #2] i)) = ![e, x, x₁, y] := by
        intro x x₁; funext i
        refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0))) i <;> simp [he]
      simp only [Gx, Semiformula.eval_ex, LogicalConnective.HomClass.map_and, eval_tpl,
        Semiformula.eval_substs, eval_pushV (d := 3), cons_addNat (d := 2), cons_addNat (d := 1), cons_addNat (d := 0), Fin.addNat_zero, hv, ih, LogicalConnective.Prop.and_eq,
        Matrix.cons_val_one, Matrix.cons_val_zero]
      change (∃ x x₁ : W, (Represents pr x ((v 0).val (pr ∘ b) (pr ∘ f)) ∧
        Represents pr x₁ ((v 1).val (pr ∘ b) (pr ∘ f))) ∧ W ⊧/![e, x, x₁, y] ι.mul) ↔
        Represents pr y ((v 0).val (pr ∘ b) (pr ∘ f) * (v 1).val (pr ∘ b) (pr ∘ f))
      constructor
      · rintro ⟨_, _, ⟨⟨x, rfl, hx⟩, ⟨x₁, rfl, hx₁⟩⟩, hop⟩
        simpa only [hx, hx₁] using (h.mul x x₁ y).mp hop
      · intro hy
        obtain ⟨x, hx⟩ := h.surj ((v 0).val (pr ∘ b) (pr ∘ f))
        obtain ⟨x₁, hx₁⟩ := h.surj ((v 1).val (pr ∘ b) (pr ∘ f))
        exact ⟨x.val, x₁.val, ⟨⟨x, rfl, hx⟩, ⟨x₁, rfl, hx₁⟩⟩,
          (h.mul x x₁ y).mpr (by rw [hx, hx₁]; exact hy)⟩

omit [ORingStructure A] in
theorem comp_cons_pr {n : ℕ} (project : W → A) (x : W) (b : Fin n → W) :
    project ∘ (x :> b) = project x :> (project ∘ b) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem eval_atomJx_onDomain (h : DomainReads ι e pr) {n : ℕ} (ε : Semiterm Target ℕ n)
    (r : Language.ORing.Rel 2) (v : Fin 2 → Semiterm ℒₒᵣ ℕ n)
    (b : Fin n → DomainAt ι e) (f : ℕ → DomainAt ι e)
    (he : ε.val (Subtype.val ∘ b) (Subtype.val ∘ f) = e) :
    (atomJx ι ε r (v 0) (v 1)).Eval (Subtype.val ∘ b) (Subtype.val ∘ f) ↔
      (Semiformula.rel r v).Eval (pr ∘ b) (pr ∘ f) := by
  have hv (x y : W) :
      (fun i => Semiterm.val (y :> x :> (Subtype.val ∘ b)) (Subtype.val ∘ f)
        (![Rew.bShift (Rew.bShift ε), #1, #0] i)) = ![e, x, y] := by
    funext i
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0)) i <;> simp [he]
  have result (x y : DomainAt ι e)
      (hx : pr x = (v 0).val (pr ∘ b) (pr ∘ f))
      (hy : pr y = (v 1).val (pr ∘ b) (pr ∘ f)) :
      W ⊧/![e, x.val, y.val] (relTx ι r) ↔ (Semiformula.rel r v).Eval (pr ∘ b) (pr ∘ f) := by
    cases r
    · rw [show (Semiformula.rel Language.ORing.Rel.eq v).Eval (pr ∘ b) (pr ∘ f) ↔
          (v 0).val (pr ∘ b) (pr ∘ f) = (v 1).val (pr ∘ b) (pr ∘ f) by
            simp [Semiformula.eval_rel]; rfl, ← hx, ← hy]
      exact (h.eq x.val y).trans (represents_val x _)
    · rw [show (Semiformula.rel Language.ORing.Rel.lt v).Eval (pr ∘ b) (pr ∘ f) ↔
          (v 0).val (pr ∘ b) (pr ∘ f) < (v 1).val (pr ∘ b) (pr ∘ f) by
            simp [Semiformula.eval_rel]; rfl, ← hx, ← hy]
      exact h.lt x y
  simp only [atomJx, Semiformula.eval_ex, LogicalConnective.HomClass.map_and, eval_tpl,
    Semiformula.eval_substs, eval_pushV (d := 2), cons_addNat (d := 1), cons_addNat (d := 0), Fin.addNat_zero, hv, eval_Gx_onDomain h _ _ b f he,
    LogicalConnective.Prop.and_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
  constructor
  · rintro ⟨_, _, ⟨⟨x, rfl, hx⟩, ⟨y, rfl, hy⟩⟩, observed⟩
    exact (result x y hx hy).mp observed
  · intro observation
    obtain ⟨x, hx⟩ := h.surj ((v 0).val (pr ∘ b) (pr ∘ f))
    obtain ⟨y, hy⟩ := h.surj ((v 1).val (pr ∘ b) (pr ∘ f))
    exact ⟨x.val, y.val, ⟨⟨x, rfl, hx⟩, ⟨y, rfl, hy⟩⟩, (result x y hx hy).mpr observation⟩

/-- Translated formulas read the source assignment on the interpreted domain.
Quantifiers range over that domain, and the marker is evaluated separately. -/
theorem eval_Jx_onDomain (h : DomainReads ι e pr) {n : ℕ} (p : Semiformula ℒₒᵣ ℕ n) :
    ∀ (ε : Semiterm Target ℕ n) (b : Fin n → DomainAt ι e) (f : ℕ → DomainAt ι e),
      ε.val (Subtype.val ∘ b) (Subtype.val ∘ f) = e →
      ((Jx ι ε p).Eval (Subtype.val ∘ b) (Subtype.val ∘ f) ↔ p.Eval (pr ∘ b) (pr ∘ f)) := by
  induction p using Semiformula.rec' with
  | hverum => intro ε b f he; simp [Jx]
  | hfalsum => intro ε b f he; simp [Jx]
  | hrel r v =>
    intro ε b f he
    rename_i k
    match k, r with
    | 2, r => exact eval_atomJx_onDomain h ε r v b f he
  | hnrel r v =>
    intro ε b f he
    rename_i k
    match k, r with
    | 2, r =>
      simp only [Jx, LogicalConnective.HomClass.map_neg, Semiformula.eval_nrel,
        LogicalConnective.Prop.neg_eq]
      exact not_congr ((eval_atomJx_onDomain h ε r v b f he).trans (by simp [Semiformula.eval_rel]))
  | hand p q ihp ihq =>
    intro ε b f he; simp [Jx, ihp ε b f he, ihq ε b f he]
  | hor p q ihp ihq =>
    intro ε b f he; simp [Jx, ihp ε b f he, ihq ε b f he]
  | hall p ih =>
    intro ε b f he
    have hd (x : W) :
        (fun i => Semiterm.val (x :> (Subtype.val ∘ b)) (Subtype.val ∘ f)
          (![Rew.bShift ε, #0] i)) = ![e, x] := by
      funext i
      refine Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0) i <;> simp [he]
    have inner (x : DomainAt ι e) :
        (Jx ι (Rew.bShift ε) p).Eval (x.val :> (Subtype.val ∘ b)) (Subtype.val ∘ f) ↔
          p.Eval (pr x :> (pr ∘ b)) (pr ∘ f) := by
      have marker : (Rew.bShift ε).val (Subtype.val ∘ (x :> b)) (Subtype.val ∘ f) = e := by
        simp [comp_cons_pr, he]
      simpa only [comp_cons_pr] using ih (Rew.bShift ε) (x :> b) f marker
    simp only [Jx, Semiformula.eval_all, LogicalConnective.HomClass.map_or,
      LogicalConnective.HomClass.map_neg, eval_tpl, hd,
      LogicalConnective.Prop.neg_eq, LogicalConnective.Prop.or_eq]
    constructor
    · intro observed a
      obtain ⟨x, rfl⟩ := h.surj a
      exact (inner x).mp ((observed x.val).resolve_left (not_not_intro x.property))
    · intro observed x
      by_cases hx : W ⊧/![e, x] ι.dom
      · exact Or.inr ((inner ⟨x, hx⟩).mpr (observed (pr ⟨x, hx⟩)))
      · exact Or.inl hx
  | hexs p ih =>
    intro ε b f he
    have hd (x : W) :
        (fun i => Semiterm.val (x :> (Subtype.val ∘ b)) (Subtype.val ∘ f)
          (![Rew.bShift ε, #0] i)) = ![e, x] := by
      funext i
      refine Fin.cases ?_ (Fin.cases ?_ fun j => j.elim0) i <;> simp [he]
    have inner (x : DomainAt ι e) :
        (Jx ι (Rew.bShift ε) p).Eval (x.val :> (Subtype.val ∘ b)) (Subtype.val ∘ f) ↔
          p.Eval (pr x :> (pr ∘ b)) (pr ∘ f) := by
      have marker : (Rew.bShift ε).val (Subtype.val ∘ (x :> b)) (Subtype.val ∘ f) = e := by
        simp [comp_cons_pr, he]
      simpa only [comp_cons_pr] using ih (Rew.bShift ε) (x :> b) f marker
    simp only [Jx, Semiformula.eval_ex, LogicalConnective.HomClass.map_and, eval_tpl, hd,
      LogicalConnective.Prop.and_eq]
    constructor
    · rintro ⟨x, hx, observed⟩
      exact ⟨pr ⟨x, hx⟩, (inner ⟨x, hx⟩).mp observed⟩
    · rintro ⟨a, ha⟩
      obtain ⟨x, rfl⟩ := h.surj a
      exact ⟨x.val, x.property, (inner x).mpr ha⟩

end OpenTuring.Arithmetic.Interpretation
