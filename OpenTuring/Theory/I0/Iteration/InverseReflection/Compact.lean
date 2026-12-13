module
public import OpenTuring.SetTheory.Classes.TransitiveClassStages
public import OpenTuring.SetTheory.Classes.EndEmbeddingStages
public import OpenTuring.Theory.I0.Iteration.Classes.Hull
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Reduction
public import OpenTuring.SetTheory.Forcing.CheckEmbedding
public import OpenTuring.SetTheory.CountableModels
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.Order.Filter.Germ.Basic

public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open Filter OpenTuring.FirstOrder.MembershipFragment
open OpenTuring.FirstOrder.MembershipFragment (Formula)

variable {V I : Type} [SetStructure V] [Nonempty V]

private def germStructure (U : Ultrafilter I) : SetStructure (Germ (U : Filter I) V) :=
  ⟨fun b a => Germ.LiftRel (fun x y : V => x ∈ y) a b⟩

/-- The equality of the ultrapower is equality modulo the ultrafilter,
so this elementary extension is an actual membership structure. -/
private theorem germ_los (U : Ultrafilter I) {n : Nat} (φ : Formula n) (v : Fin n → I → V) :
    letI := germStructure (V := V) U
    φ.eval (· ∈ ·) (fun k => (v k : Germ (U : Filter I) V)) ↔ ∀ᶠ i in U, φ.eval (· ∈ ·) (fun k => v k i) := by
  classical
  letI := germStructure (V := V) U
  induction φ with
  | mem a b => exact Germ.liftRel_coe
  | eq a b => exact Germ.coe_eq
  | bot => exact eventually_const.symm
  | imp p q hp hq =>
    exact ((hp v).imp (hq v)).trans Ultrafilter.eventually_imp.symm
  | @ex k p ih =>
    let lifts (f : I → V) : Fin (k+1) → I → V := Fin.cases f v
    have insert (f : I → V) : (fun k => (lifts f k : Germ (U : Filter I) V)) =
        Fin.cases (f : Germ (U : Filter I) V) (fun k => (v k : Germ (U : Filter I) V)) := by
      funext k; exact Fin.cases rfl (fun _ => rfl) k
    have atI (f : I → V) (i : I) :
        (fun k => lifts f k i) = Fin.cases (f i) (fun k => v k i) := by
      funext k; exact Fin.cases rfl (fun _ => rfl) k
    constructor
    · rintro ⟨g,valid⟩
      induction g using Germ.inductionOn with
      | h f =>
        have ok := (ih (lifts f)).mp ((insert f).symm ▸ valid)
        exact ok.mono fun i hit => ⟨f i,atI f i ▸ hit⟩
    · intro many
      let f (i : I) := Classical.epsilon (fun x : V => p.eval (· ∈ ·) (Fin.cases x (fun k => v k i)))
      refine ⟨(f : Germ (U : Filter I) V),(insert f) ▸ (ih (lifts f)).mpr ?_⟩
      exact many.mono fun i h => (atI f i).symm ▸ Classical.epsilon_spec h

/-- A finitely realized type over particular parameters is realized in an
elementary extension of the original structure. In particular, this also
preserves fixed arithmetic sentences involving nonstandard proof codes. -/
theorem elementary_extension_realizing {n : Nat} (v : Fin n → V) (test : I → Formula (n+1))
    (finite : ∀ F : Finset I, ∃ x : V, ∀ i ∈ F, (test i).eval (· ∈ ·) (Fin.cases x v)) :
    ∃ (M : Type) (s : SetStructure M) (_ : Nonempty M) (e : V → M) (x : M),
      (∀ {k : Nat} (φ : Formula k) (a : Fin k → V), φ.eval (· ∈ ·) a ↔ φ.eval (· ∈ ·) (e ∘ a)) ∧
      ∀ i, (test i).eval (· ∈ ·) (Fin.cases x (e ∘ v)) := by
  classical
  let U := Ultrafilter.of (atTop : Filter (Finset I))
  let M := Germ (U : Filter (Finset I)) V
  letI : SetStructure M := germStructure U
  let e (a : V) : M := (fun _ : Finset I => a)
  let f (F : Finset I) := Classical.choose (finite F)
  have fresh (i : I) : ∀ᶠ F : Finset I in U, i ∈ F :=
    Ultrafilter.of_le (atTop : Filter (Finset I)) ((eventually_ge_atTop ({i} : Finset I)).mono fun F inc => inc (Finset.mem_singleton_self i))
  refine ⟨M,inferInstance,⟨(f : M)⟩,e,(f : M),fun φ a => ?_,fun i => ?_⟩
  · exact eventually_const.symm.trans (germ_los U φ (fun k _ => a k)).symm
  · let env : Fin (n+1) → Finset I → V := Fin.cases f (fun k _ => v k)
    have image : (fun k => (env k : M)) = Fin.cases (f : M) (e ∘ v) := by
      funext k; exact Fin.cases rfl (fun _ => rfl) k
    rw [← image]
    apply (germ_los U _ env).mpr
    refine (fresh i).mono fun F hi => ?_
    have args : (fun k => env k F) = Fin.cases (f F) v := by
      funext k; exact Fin.cases rfl (fun _ => rfl) k
    rw [args]
    exact Classical.choose_spec (finite F) i hi

/-- When the original model is externally countable, its entire image
and the new parameter fit in one countable elementary substructure of
the germ extension. This allows subsequent ground-generic filters. -/
theorem countable_extension_realizing {n : Nat} (v : Fin n → V) (test : I → Formula (n+1))
    (finite : ∀ F : Finset I, ∃ x : V, ∀ i ∈ F, (test i).eval (· ∈ ·) (Fin.cases x v)) :
    ∃ (M : Type) (s : SetStructure M) (_ : Nonempty M) (e : V → M) (x : M),
      (Countable V → Countable M) ∧
      (∀ {k : Nat} (φ : Formula k) (a : Fin k → V), φ.eval (· ∈ ·) a ↔ φ.eval (· ∈ ·) (e ∘ a)) ∧
      ∀ i, (test i).eval (· ∈ ·) (Fin.cases x (e ∘ v)) := by
  classical
  obtain ⟨W,sets,nonempty,f,t,elem,sat⟩ := elementary_extension_realizing v test finite
  by_cases count : Countable V
  · let label : Option V → W := fun a => a.elim t f
    obtain ⟨H,st,inh,small,e,named,evaluates,transfer⟩ := OpenTuring.SetTheory.CountableModels.elementary_with_parameters W label
    let g : V → H := fun a => named (some a)
    let point := named none
    have commute (a : V) : e (g a) = f a := evaluates (some a)
    have name : e point = t := evaluates none
    have pure {k : Nat} (φ : Formula k) (a : Fin k → H) : φ.eval (· ∈ ·) a ↔ φ.eval (· ∈ ·) (e ∘ a) :=
      (toFormula_eval φ a).symm.trans ((transfer (toFormula φ) a).trans (toFormula_eval φ _))
    refine ⟨H,st,inh,g,point,fun _ => small,fun φ a => ?_,fun i => ?_⟩
    · have eq : e ∘ (g ∘ a) = f ∘ a := funext fun k => commute (a k)
      have law := pure φ (g ∘ a)
      rw [eq] at law
      exact (elem φ a).trans law.symm
    · apply (pure _ _).mpr
      have eq : e ∘ (Fin.cases (motive := fun _ => H) point (g ∘ v)) = Fin.cases t (f ∘ v) := by
        funext k; exact Fin.cases name (fun i => commute (v i)) k
      rw [eq]
      exact sat i
  · exact ⟨W,sets,nonempty,f,t,fun impossible => (count impossible).elim,elem,sat⟩

/-- The same parameter-preserving compactness principle directly for
Foundation's membership-language formulas. -/
theorem realize_set_type {n : Nat} (v : Fin n → V) (test : I → SetTheorySemisentence (n+1))
    (finite : ∀ F : Finset I, ∃ x : V, ∀ i ∈ F, (test i).Evalb (Fin.cases x v)) :
    ∃ (M : Type) (s : SetStructure M) (_ : Nonempty M) (e : V → M) (x : M),
      (Countable V → Countable M) ∧
      (∀ {k : Nat} (φ : Formula k) (a : Fin k → V), φ.eval (· ∈ ·) a ↔ φ.eval (· ∈ ·) (e ∘ a)) ∧
      ∀ i, (test i).Evalb (Fin.cases x (e ∘ v)) := by
  have quote {T : Type} [SetStructure T] (φ : SetTheorySemisentence (n+1)) (a : Fin (n+1) → T) :
      (lower φ id Empty.elim).eval (· ∈ ·) a ↔ φ.Evalb a := by
    simpa only [Function.comp_id,Empty.eq_elim,Semiformula.Evalb.eq_1] using lower_eval φ id Empty.elim a
  obtain ⟨M,st,nonempty,e,x,small,transfer,sat⟩ := countable_extension_realizing v (fun i => lower (test i) id Empty.elim) fun F => by
    obtain ⟨z,ok⟩ := finite F
    exact ⟨z,fun i hi => (quote _ _).mpr (ok i hi)⟩
  exact ⟨M,st,nonempty,e,x,small,transfer,fun i => (quote _ _).mp (sat i)⟩

end OpenTuring.Theory.I0.Iteration.InverseReflection
