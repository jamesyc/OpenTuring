module
public import OpenTuring.Arithmetic.Interpretation.DirectReading
public import OpenTuring.Arithmetic.Interpretation.StandardSemantics

/-! A total-domain arithmetic reading obtained from a direct interpretation.
Objects outside the interpreted domain represent zero. All retraction and
operation graphs are fixed formulas built from the supplied templates; the
model-specific projection appears only in the semantic correctness proof. -/
@[expose] public section
namespace OpenTuring.Arithmetic.Interpretation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic OpenTuring.FirstOrder

variable {Host : Language}

/-- An ambient object is represented by itself when it belongs to the direct
domain, and by the direct zero otherwise. The representative is guarded. -/
def retraction (P : DirectTemplates Host ℒₒᵣ) : Semisentence Host 2 :=
  “x y. %P.domain y ∧
    ((%P.domain x ∧ %(P.rel .eq) x y) ∨ (¬%P.domain x ∧ %(P.func .zero) y))”

def totalized (P : DirectTemplates Host ℒₒᵣ) : Interp Host where
  mark := ⊤
  dom := ⊤
  eq := “e x y. ∃ a b, !(retraction P) x a ∧ !(retraction P) y b ∧ %(P.rel .eq) a b”
  lt := “e x y. ∃ a b, !(retraction P) x a ∧ !(retraction P) y b ∧ %(P.rel .lt) a b”
  zero := “e x. ∃ a, !(retraction P) x a ∧ %(P.func .zero) a”
  one := “e x. ∃ a, !(retraction P) x a ∧ %(P.func .one) a”
  add := “e x y z. ∃ a b c, !(retraction P) x a ∧ !(retraction P) y b ∧
    !(retraction P) z c ∧ %(P.func .add) c a b”
  mul := “e x y z. ∃ a b c, !(retraction P) x a ∧ !(retraction P) y b ∧
    !(retraction P) z c ∧ %(P.func .mul) c a b”

variable {P : DirectTemplates Host ℒₒᵣ} {W A : Type*}
    [Tarski.Structure Host W] [ORingStructure A] (R : P.ModelReading W A)

open Classical in
noncomputable def totalProject (x : W) : A :=
  if h : P.domain.val ![x] then ((R.domain x).mp h).choose else 0

theorem totalProject_of_domain (x : W) (h : P.domain.val ![x]) :
    R.embed (totalProject R x) = x := by
  rw [totalProject,dite_eq_left h]
  exact ((R.domain x).mp h).choose_spec

@[simp] theorem totalProject_embed (a : A) : totalProject R (R.embed a) = a :=
  R.embed.injective (totalProject_of_domain R _ (R.domainAt a))

theorem totalProject_surjective : Function.Surjective (totalProject R) :=
  fun a => ⟨R.embed a,totalProject_embed R a⟩

theorem direct_eq (a b : A) : (P.rel .eq).val ![R.embed a,R.embed b] ↔ a=b := by
  simpa [Arithmetic.standardModel,Matrix.comp_vecCons',Matrix.constant_eq_singleton]
    using! R.relation Language.ORing.Rel.eq ![a,b]

theorem direct_lt (a b : A) : (P.rel .lt).val ![R.embed a,R.embed b] ↔ a<b := by
  simpa [Arithmetic.standardModel,Matrix.comp_vecCons',Matrix.constant_eq_singleton]
    using! R.relation Language.ORing.Rel.lt ![a,b]

theorem direct_zero (a : A) : (P.func .zero).val ![R.embed a] ↔ a=0 := by
  simpa [Arithmetic.standardModel,Matrix.comp_vecCons',Matrix.constant_eq_singleton]
    using! R.function Language.ORing.Func.zero ![] a

theorem direct_one (a : A) : (P.func .one).val ![R.embed a] ↔ a=1 := by
  simpa [Arithmetic.standardModel,Matrix.comp_vecCons',Matrix.constant_eq_singleton]
    using! R.function Language.ORing.Func.one ![] a

theorem direct_add (a b c : A) :
    (P.func .add).val ![R.embed c,R.embed a,R.embed b] ↔ c=a+b := by
  simpa [Arithmetic.standardModel,Matrix.comp_vecCons',Matrix.constant_eq_singleton]
    using! R.function Language.ORing.Func.add ![a,b] c

theorem direct_mul (a b c : A) :
    (P.func .mul).val ![R.embed c,R.embed a,R.embed b] ↔ c=a*b := by
  simpa [Arithmetic.standardModel,Matrix.comp_vecCons',Matrix.constant_eq_singleton]
    using! R.function Language.ORing.Func.mul ![a,b] c

theorem retraction_eval (x y : W) :
    W ⊧/![x,y] (retraction P) ↔ y = R.embed (totalProject R x) := by
  have shape : W ⊧/![x,y] (retraction P) ↔
      P.domain.val ![y] ∧ ((P.domain.val ![x] ∧ (P.rel .eq).val ![x,y]) ∨
        (¬P.domain.val ![x] ∧ (P.func .zero).val ![y])) := by simp [retraction]
  rw [shape]
  by_cases h : P.domain.val ![x]
  · obtain ⟨a,rfl⟩ := (R.domain x).mp h
    simp only [h,true_and,not_true_eq_false,false_and,or_false,totalProject_embed]
    constructor
    · rintro ⟨hy,eq⟩
      obtain ⟨b,rfl⟩ := (R.domain y).mp hy
      exact congrArg R.embed ((direct_eq R a b).mp eq).symm
    · rintro rfl
      exact ⟨R.domainAt a,(direct_eq R a a).mpr rfl⟩
  · rw [totalProject,dite_eq_right h]
    simp only [h,false_and,not_false_eq_true,true_and,false_or]
    constructor
    · rintro ⟨hy,eq⟩
      obtain ⟨b,rfl⟩ := (R.domain y).mp hy
      exact congrArg R.embed ((direct_zero R b).mp eq)
    · rintro rfl
      exact ⟨R.domainAt 0,(direct_zero R 0).mpr rfl⟩

theorem reads_totalized (e : W) : Reads (totalized P) e (totalProject R) where
  surj := totalProject_surjective R
  dom _ := by simp [totalized]
  eq x y := by
    simp only [totalized,Semiformula.Evalb.eq_1]
    simp [retraction_eval R,direct_eq R]
  lt x y := by
    simp only [totalized,Semiformula.Evalb.eq_1]
    simp [retraction_eval R,direct_lt R]
  zero x := by
    simp only [totalized,Semiformula.Evalb.eq_1]
    simp [retraction_eval R,direct_zero R]
  one x := by
    simp only [totalized,Semiformula.Evalb.eq_1]
    simp [retraction_eval R,direct_one R]
  add x y z := by
    simp only [totalized,Semiformula.Evalb.eq_1]
    simp [retraction_eval R,direct_add R,eq_comm]
  mul x y z := by
    simp only [totalized,Semiformula.Evalb.eq_1]
    simp [retraction_eval R,direct_mul R,eq_comm]

end OpenTuring.Arithmetic.Interpretation
