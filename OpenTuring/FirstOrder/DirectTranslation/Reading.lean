module
public import OpenTuring.FirstOrder.DirectTranslation.Composition

/-! Open-formula semantics for an exact model reading of a direct
interpretation. This strengthens the existing sentence reading without
adding a new syntax translation. Both free and bound assignments are
transported by the supplied embedding. -/
@[expose] public section
namespace OpenTuring.FirstOrder.DirectTranslation
open FFL FFL.FirstOrder

variable {H G : Language} [H.Eq] [G.Eq] {T : Theory H} [𝗘𝗤 H ⪯ T]
variable (D : DirectTranslation T G)
variable {M N : Type*} [Tarski.Structure H M] [Nonempty M]
variable [Tarski.Structure.Eq H M] [M↓[H] ⊧* T]
variable [Tarski.Structure G N]

/-- The actual guest points and the interpretation's guarded subtype are
equivalent because the reading describes exactly that domain. -/
noncomputable def readingEquiv (R : D.toTemplates.ModelReading M N) : N ≃ D.Model M := by
  let point (x : N) : D.Model M := ⟨R.embed x, R.domainAt x⟩
  apply Equiv.ofBijective point
  constructor
  · exact fun _ _ same => R.embed.injective (congrArg Model.val same)
  · intro x
    obtain ⟨a, same⟩ := (R.domain _).mp x.dom
    exact ⟨a, Model.val_inj_iff.mp same⟩

omit [Nonempty M] [Tarski.Structure.Eq H M] [M↓[H] ⊧* T] in
@[simp] theorem readingEquiv_val (R : D.toTemplates.ModelReading M N) (x : N) :
    (D.readingEquiv R x).val = R.embed x := rfl

theorem eval_of_reading (R : D.toTemplates.ModelReading M N)
    {ξ : Type*} {n : Nat} (p : Semiformula G ξ n) (bound : Fin n → N) (free : ξ → N) :
    (D.translate p).Eval (R.embed ∘ bound) (R.embed ∘ free) ↔ p.Eval bound free := by
  let e := D.readingEquiv R
  have translated := Model.eval_translate_iff (π := D) (φ := p)
    (e := e ∘ bound) (ε := e ∘ free)
  have semantic := Tarski.Structure.ElementaryEquiv.eval_iff_of_equiv e
    (f₁ := free) (f₂ := e ∘ free) (b₁ := bound) (b₂ := e ∘ bound)
    (fun _ => rfl) (fun _ => rfl)
    (by
      intro k symbol first second same
      obtain rfl : e ∘ first = second := funext same
      exact (R.relation symbol first).symm)
    (by
      intro k symbol first second same
      obtain rfl : e ∘ first = second := funext same
      exact Model.func_iff.mpr ((R.function symbol first _).mpr rfl)) p
  exact translated.trans semantic.symm

theorem evalb_of_reading (R : D.toTemplates.ModelReading M N)
    {n : Nat} (p : Semisentence G n) (bound : Fin n → N) :
    (D.translate p).Evalb (R.embed ∘ bound) ↔ p.Evalb bound := by
  simpa only [Semiformula.Evalb, Empty.eq_elim] using D.eval_of_reading R p bound Empty.elim

theorem evalb_one_of_reading (R : D.toTemplates.ModelReading M N)
    (p : Semisentence G 1) (x : N) :
    (D.translate p).Evalb ![R.embed x] ↔ p.Evalb ![x] := by
  simpa only [Matrix.comp₁] using D.evalb_of_reading R p ![x]

theorem evalb_two_of_reading (R : D.toTemplates.ModelReading M N)
    (p : Semisentence G 2) (x y : N) :
    (D.translate p).Evalb ![R.embed x,R.embed y] ↔ p.Evalb ![x,y] := by
  simpa only [Matrix.comp₂] using D.evalb_of_reading R p ![x,y]

end OpenTuring.FirstOrder.DirectTranslation
