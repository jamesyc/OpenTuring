module

public import OpenTuring.SetTheory.Arithmetic.OmegaPresentation
public import OpenTuring.Theory.ZF.Adapters.Membership
public import OpenTuring.Arithmetic.Model.Curried

open OpenTuring.SetTheory.Axioms

open OpenTuring.Logic.Membership

/-! Definable arithmetic induction follows from the least inductive set axiom
and the ZF schemas. All parameters of the arithmetic formula are retained. -/

@[expose] public section

namespace OpenTuring.SetTheory.Arithmetic.OmegaPresentation

open OpenTuring.Theory.ZF
open _root_.FirstOrder _root_.FirstOrder.Language OpenTuring.Arithmetic.Model
open OpenTuring.SetTheory.Arithmetic OpenTuring.Theory.ZF ScopedFormula

variable {A : Type} [L_arith.Structure A] {V : Type u} {E : V → V → Prop}
variable (I : OmegaPresentation A E)

private theorem id_graph_restricted {P : A → Prop} (hp : Definable1 A P) :
    OpenTuring.SetTheory.Membership.PureBinary E (fun x y => x = y ∧ ∃ a, I.val a = x ∧ P a) := by
  obtain ⟨k,ps,p,mean⟩ := hp
  have means (a : A) : P a ↔ p.Realize default (Fin.snoc ps a) := by
    simpa only [Fin.append_right_eq_snoc, Matrix.cons_val_zero] using mean ![a]
  let ρ : Fin (k+1) → Fin (k+2) := Fin.snoc (α := fun _ => Fin (k+2))
    (fun i => (⟨i.val+2,by omega⟩ : Fin (k+2))) 0
  let env : Nat → V := fun i => if h : i < k then I.val (ps ⟨i,h⟩) else I.val (zeroA A)
  refine OpenTuring.SetTheory.Membership.PureBinary.of_scoped (both (eqAt 0 1) (both (natF 0) (formulaGraph ρ p))) env ?_
  intro x y
  simp only [eval_formula_both,eval_formula_eqAt,holds_natF,Fin.val_zero,Fin.val_one,pushValue]
  apply and_congr_right
  rintro rfl
  have he (a : A) : ∀ i, pushValue (pushValue env (I.val a)) (I.val a) (ρ i) =
          I.val ((Fin.snoc (α := fun _ => A) ps a) i) := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [ρ,pushValue]
    · simp [ρ,pushValue,env]
  constructor
  · rintro ⟨hn,h⟩
    obtain ⟨a,rfl⟩ := (I.naturals _).mp hn
    exact ⟨a,rfl,(means a).mpr ((I.formulaGraph_correct p ρ _ _ (he a)).mp h)⟩
  · rintro ⟨a,rfl,ha⟩
    exact ⟨(I.naturals _).mpr ⟨a,rfl⟩,(I.formulaGraph_correct p ρ _ _ (he a)).mpr ((means a).mp ha)⟩

include I

theorem definable_induction (M : Model E) {P : A → Prop} (defP : Definable1 A P)
    (h0 : P (zeroA A)) (hs : ∀ a, P a → P (succA A a)) (a : A) : P a := by
  have exw := M fixedOmega (Or.inl (by simp [FixedAxiom])) (fun _ => I.val (zeroA A))
  obtain ⟨w,hw⟩ : ∃ w, Omega E w := by
    simpa only [fixedOmega,OpenTuring.Logic.Membership.eval,pushValue,Omega,Inductive,OpenTuring.SetTheory.Arithmetic.Empty,
      Succ,iff_def] using exw
  have member (t : A) : E (I.val t) w := by
    obtain ⟨v,hv,ht⟩ := (I.naturals _).mpr ⟨t,rfl⟩
    exact hv.2 w hw.1 _ ht
  obtain ⟨s,hset⟩ := (OpenTuring.Logic.FirstOrder.ZFModel.pureSchemas M).replacement _
    (I.id_graph_restricted defP)
    (fun _ _ _ h k => h.1.symm.trans k.1) w
  have spec (t : A) : E (I.val t) s ↔ P t := by
    constructor
    · intro h
      obtain ⟨x,_,rfl,u,hu,hp⟩ := (hset _).mp h
      rwa [I.injective hu] at hp
    · intro ht
      exact (hset _).mpr ⟨_,member t,rfl,t,rfl,ht⟩
  have ind : Inductive E s := by
    refine ⟨⟨_,(I.zero _).mpr rfl,(spec _).mpr h0⟩,?_⟩
    intro x hx
    obtain ⟨y,_,rfl,t,rfl,ht⟩ := (hset _).mp hx
    exact ⟨_,(I.succ _ _).mpr rfl,(spec _).mpr (hs t ht)⟩
  exact (spec _).mp (hw.2 s ind _ (member a))

/-- The six finite Peano equations plus a presentation of a ZF model's
naturals give full first-order PA, including all parameterized induction axioms. -/
theorem models_PA (M : Model E)
    (hn : ∀ a, succA A a ≠ zeroA A)
    (hi : ∀ a b, succA A a = succA A b → a = b)
    (ha0 : ∀ a, addA A a (zeroA A) = a)
    (has : ∀ a b, addA A a (succA A b) = succA A (addA A a b))
    (hm0 : ∀ a, mulA A a (zeroA A) = zeroA A)
    (hms : ∀ a b, mulA A a (succA A b) = addA A (mulA A a b) a) : A ⊨ PA := by
  apply model_of_capabilities (family := fun _ _ => True)
  · exact ⟨hn, fun e => hi _ _ e, ha0, has, hm0, hms⟩
  · intro n φ _ ps h0 hs a
    exact I.definable_induction M (P := fun x => φ.Realize default (Fin.snoc ps x))
      ⟨n, ps, φ, fun xs => by rw [Fin.append_right_eq_snoc]⟩ h0 hs a

end OpenTuring.SetTheory.Arithmetic.OmegaPresentation
