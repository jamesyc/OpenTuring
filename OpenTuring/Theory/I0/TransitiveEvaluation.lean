module
public import OpenTuring.Theory.I0.TransitiveRepresentatives
public import OpenTuring.Theory.I0.UltrapowerRealization
import Mathlib.Tactic.FinCases

/-! The evaluation relation from the inner model gives the outer model its
proper ultrapower. The general local-collapse theorem identifies all its values. -/
public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Coding.FormulaWords
open OpenTuring.SetTheory.Classes (TransitiveClass)

namespace OpenTuring.Theory.I0
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment
open OpenTuring.SetTheory.Classes

variable {V : Type} [SetStructure V]
variable {P : V → Prop} [TransitiveClass P]
local notation "Point" => Subtype P

private noncomputable def innerFormula : SetTheorySemiformula V 4 :=
  TransitiveClass.relativize P (lower ultrapowerValueDef id Empty.elim)

private def innerValue (X U : Point) (a y : V) : Prop :=
  P a ∧ P y ∧ (innerFormula (P := P)).Eval ![X.val, U.val, a, y] id

private theorem innerValue_defined (X U : Point) : ℒₛₑₜ-relation[V] (innerValue X U) := by
  let args : Fin 4 → SetTheorySemiterm V 2 := ![&X.val, &U.val, #0, #1]
  have relation : ℒₛₑₜ-relation[V] (fun a y => (innerFormula (P := P)).Eval ![X.val, U.val, a, y] id) := by
    refine ⟨(Rew.subst args) ▹ innerFormula (P := P), fun env => ?_⟩
    have values : Semiterm.val env id ∘ args = ![X.val, U.val, env 0, env 1] := by
      simp [args, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
    rw [Semiformula.eval_substs, values]
  let pc := TransitiveClass.defined (P := P)
  exact (pc.retraction ![0]).and ((pc.retraction ![1]).and relation)

private theorem innerValue_iff (X U a y : Point) : innerValue X U a.val y.val ↔ ValueAt X U a y := by
  let env : Fin 4 → Point := ![X, U, a, y]
  have slots : (fun i => (env i).val) = ![X.val, U.val, a.val, y.val] := by
    funext i
    fin_cases i <;> rfl
  rw [innerValue, and_iff_right a.property, and_iff_right y.property, innerFormula, ← slots,
    TransitiveClass.relativize_eval, lower_eval]
  simp only [Function.comp_id, Empty.eq_elim, ValueAt, env, Semiformula.Evalb.eq_1]

variable [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Whenever the class contains every ordinal and the carrier is transitive,
the outer model computes exactly the same ultrapower values. -/
theorem transitive_ultrapower (X U : Point) (transitive : IsTransitive X.val)
    (ords : ∀ a : Ordinal V, P a.val) (collapse : realizesUltrapowerDef.Evalb ![X,U]) :
    realizesUltrapowerDef.Evalb ![X.val,U.val] ∧
    ∀ f : Point, Admissible X f → ∀ y : V,
      ValueAt X.val U.val f.val y ↔ ∃ z : Point, y = z.val ∧ ValueAt X U f z := by
  have internal := (realizes_ultrapower_eval X U).mp collapse
  have built := TransitiveClass.constructible_iff X transitive ords
  have present {y : V} (hy : RelativeConstructible X.val y) : P y :=
    TransitiveClass.contains_constructible X transitive ords hy
  have ad := fun f => class_admissible_iff X f transitive ords
  let loc (f : V) (hf : Admissible X.val f) : Point := ⟨f, admissible_in_class X transitive ords hf⟩
  have seed : SeedEvaluation X.val U.val (innerValue X U) := by
    refine ⟨innerValue_defined X U, ?_, ?_, ?_⟩
    · intro f hf
      let a := loc f hf
      obtain ⟨b, hb, unique⟩ := internal.1 a ((ad a).mpr hf)
      refine ⟨b.val, ⟨(built b).mp hb.1, (innerValue_iff X U a b).mpr hb.2⟩, ?_⟩
      rintro y ⟨hy, value⟩
      let c : Point := ⟨y, value.2.1⟩
      exact congrArg Subtype.val (unique c ⟨(built c).mpr hy, (innerValue_iff X U a c).mp value⟩)
    · intro y hy
      let b : Point := ⟨y, present hy⟩
      obtain ⟨a, ha, atB⟩ := internal.2.1 b ((built b).mpr hy)
      exact ⟨a.val, (ad a).mp ha, (innerValue_iff X U a b).mpr atB⟩
    · intro f g x y hf hg _ _ fx gy
      let a := loc f hf
      let b := loc g hg
      let c : Point := ⟨x, fx.2.1⟩
      let d : Point := ⟨y, gy.2.1⟩
      have cmp := (internal.2.2 a b ((ad a).mpr hf) ((ad b).mpr hg) c d
        ((innerValue_iff X U a c).mp fx) ((innerValue_iff X U b d).mp gy)).2.2
      exact ⟨Subtype.ext_iff.symm.trans (cmp.1.trans (class_codeEqual_iff U a b)),
        cmp.2.trans (class_codeMember_iff U a b)⟩
  obtain ⟨realizes, values⟩ := realizes_of_seed_evaluation seed
  refine ⟨realizes, fun f hf y => ?_⟩
  rw [values f.val ((ad f).mp hf) y]
  constructor
  · rintro ⟨_, v⟩
    exact ⟨⟨y, v.2.1⟩, rfl, (innerValue_iff X U f ⟨y, v.2.1⟩).mp v⟩
  · rintro ⟨z, rfl, hit⟩
    obtain ⟨_, _, cmp⟩ := internal
    exact ⟨(built z).mp (cmp f f hf hf z z hit hit).1, (innerValue_iff X U f z).mpr hit⟩

end OpenTuring.Theory.I0
