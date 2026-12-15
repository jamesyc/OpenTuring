module

public import OpenTuring.Arithmetic.Interpretation.GraphInputSemantics

/-! Evaluation of the marker translation on a definable subdomain. -/

@[expose] public section

namespace OpenTuring.Arithmetic.Interpretation

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {Target : Language}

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

open GraphInputSemantics (eval_template eval_push cons_add)

theorem eval_Gx_onDomain (h : DomainReads ι e pr) {n : ℕ} (ε : Semiterm Target ℕ n) (t : Semiterm ℒₒᵣ ℕ n)
    (b : Fin n → DomainAt ι e) (f : ℕ → DomainAt ι e)
    (he : ε.val (Subtype.val ∘ b) (Subtype.val ∘ f) = e) (y : W) :
    (GxFor ι ε t).Eval (y :> (Subtype.val ∘ b)) (Subtype.val ∘ f) ↔
      Represents pr y (t.val (pr ∘ b) (pr ∘ f)) := by
  have inputs : GraphInputSemantics.Inputs (project := pr) (Subtype.val ∘ b) (Subtype.val ∘ f)
      (pr ∘ b) (pr ∘ f) t := by
    induction t with
    | bvar i => exact ⟨b i, rfl, rfl⟩
    | fvar i => exact ⟨f i, rfl, rfl⟩
    | func _ _ ih => exact ih
  exact GraphInputSemantics.eval_graph h ε t _ _ _ _ inputs he y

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
  simp only [atomJx, Semiformula.eval_ex, LogicalConnective.HomClass.map_and, eval_template,
    Semiformula.eval_substs, eval_push (d := 2), cons_add (d := 1), cons_add (d := 0), Fin.addNat_zero, hv, eval_Gx_onDomain h _ _ b f he,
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
      LogicalConnective.HomClass.map_neg, eval_template, hd,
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
    simp only [Jx, Semiformula.eval_ex, LogicalConnective.HomClass.map_and, eval_template, hd,
      LogicalConnective.Prop.and_eq]
    constructor
    · rintro ⟨x, hx, observed⟩
      exact ⟨pr ⟨x, hx⟩, (inner ⟨x, hx⟩).mp observed⟩
    · rintro ⟨a, ha⟩
      obtain ⟨x, rfl⟩ := h.surj a
      exact ⟨x.val, x.property, (inner x).mpr ha⟩

end OpenTuring.Arithmetic.Interpretation
