module
public import OpenTuring.Arithmetic.Interpretation.DomainSemantics
@[expose] public section
/-! # Meaning of the marker translation

If at the marker value `e` the templates read an ℒₒᵣ-structure `A` through a surjection
`pr : W → A` (the domain template is trivially true), then `Jx ι ε p` holds in `W` exactly when
`p` holds in `A` at the projected assignment (`eval_Jx`). -/
namespace OpenTuring.Arithmetic.Interpretation

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {Target : Language} (ι : Interp Target)

/-- The templates at `e` read `A` through `pr`. -/
structure Reads {W A : Type*} [Tarski.Structure Target W] [ORingStructure A] (e : W) (pr : W → A) : Prop where
  surj : Function.Surjective pr
  dom : ∀ x, W ⊧/![e, x] ι.dom
  eq : ∀ x y, W ⊧/![e, x, y] ι.eq ↔ pr x = pr y
  lt : ∀ x y, W ⊧/![e, x, y] ι.lt ↔ pr x < pr y
  zero : ∀ y, W ⊧/![e, y] ι.zero ↔ pr y = 0
  one : ∀ y, W ⊧/![e, y] ι.one ↔ pr y = 1
  add : ∀ a b y, W ⊧/![e, a, b, y] ι.add ↔ pr a + pr b = pr y
  mul : ∀ a b y, W ⊧/![e, a, b, y] ι.mul ↔ pr a * pr b = pr y

variable {ι}
variable {W A : Type*} [Tarski.Structure Target W] [ORingStructure A] {e : W} {pr : W → A}

omit [ORingStructure A] in
private theorem represents_total (all : ∀ x, W ⊧/![e, x] ι.dom) (y : W) (a : A) :
    Represents (ι := ι) (e := e) (pr ∘ Subtype.val) y a ↔ pr y = a :=
  ⟨by rintro ⟨x, rfl, hx⟩; exact hx,
    fun h => ⟨⟨y, all y⟩, rfl, h⟩⟩

/-- The original total-domain reading gives a reading on the definable domain. -/
theorem Reads.onDomain (h : Reads ι e pr) : DomainReads ι e (pr ∘ Subtype.val) where
  surj a := by
    obtain ⟨x, hx⟩ := h.surj a
    exact ⟨⟨x, h.dom x⟩, hx⟩
  eq y x := (h.eq y x.val).trans (represents_total h.dom y _).symm
  lt x y := h.lt x.val y.val
  zero y := (h.zero y).trans (represents_total h.dom y _).symm
  one y := (h.one y).trans (represents_total h.dom y _).symm
  add x y z := (h.add x.val y.val z).trans
    (eq_comm.trans (represents_total (pr := pr) h.dom z _).symm)
  mul x y z := (h.mul x.val y.val z).trans
    (eq_comm.trans (represents_total (pr := pr) h.dom z _).symm)

theorem eval_Gx (h : Reads ι e pr) {n : ℕ} (ε : Semiterm Target ℕ n) (t : Semiterm ℒₒᵣ ℕ n)
    (b : Fin n → W) (f : ℕ → W) (he : ε.val b f = e) (y : W) :
    (GxFor ι ε t).Eval (y :> b) f ↔ pr y = t.val (pr ∘ b) (pr ∘ f) := by
  have result := eval_Gx_onDomain h.onDomain ε t (fun i => ⟨b i, h.dom (b i)⟩)
    (fun i => ⟨f i, h.dom (f i)⟩) he y
  change (GxFor ι ε t).Eval (y :> b) f ↔
    Represents (ι := ι) (e := e) (pr ∘ Subtype.val) y (t.val (pr ∘ b) (pr ∘ f)) at result
  exact result.trans (represents_total h.dom y _)

lemma eval_atomJx (h : Reads ι e pr) {n : ℕ} (ε : Semiterm Target ℕ n) (r : Language.ORing.Rel 2)
    (v : Fin 2 → Semiterm ℒₒᵣ ℕ n) (b : Fin n → W) (f : ℕ → W) (he : ε.val b f = e) :
    (atomJx ι ε r (v 0) (v 1)).Eval b f ↔ (Semiformula.rel r v).Eval (pr ∘ b) (pr ∘ f) :=
  eval_atomJx_onDomain h.onDomain ε r v (fun i => ⟨b i, h.dom (b i)⟩)
    (fun i => ⟨f i, h.dom (f i)⟩) he

theorem eval_Jx (h : Reads ι e pr) {n : ℕ} (p : Semiformula ℒₒᵣ ℕ n) :
    ∀ (ε : Semiterm Target ℕ n) (b : Fin n → W) (f : ℕ → W), ε.val b f = e →
      ((Jx ι ε p).Eval b f ↔ p.Eval (pr ∘ b) (pr ∘ f)) :=
  fun ε b f he => eval_Jx_onDomain h.onDomain p ε (fun i => ⟨b i, h.dom (b i)⟩)
    (fun i => ⟨f i, h.dom (f i)⟩) he

end OpenTuring.Arithmetic.Interpretation
