module
public import OpenTuring.SetTheory.Omega.ArithmeticReader
public import OpenTuring.SetTheory.GateModel.ZFModel

/-! Read arithmetic in a model of ZF without Foundation using its well-founded part. -/
@[expose] public section
namespace OpenTuring.OmegaInterpretation.WellFoundedReader
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.GateModel OpenTuring.Arithmetic.Interpretation

def wfSetFormula : SetTheorySemisentence 1 := “a. ∃ t, a ∈ t ∧
  (∀ y ∈ t, ∀ z ∈ y, z ∈ t) ∧
  ∀ s, (∀ z ∈ s, z ∈ t) → (∃ z, z ∈ s) → ∃ m ∈ s, ∀ z ∈ s, z ∉ m”

theorem wfSetFormula_eval {V : Type} [SetStructure V] (a : V) :
    wfSetFormula.Eval ![a] Empty.elim ↔ IsWF a := by
  simp [wfSetFormula, IsWF, IsTransSet, InternallyWellFoundedSet]

/-- Send every hereditary set to itself and every other set to the empty set. -/
def normalForm : SetTheorySemisentence 2 :=
  “y x. (!wfSetFormula x ∧ y = x) ∨ (¬!wfSetFormula x ∧ ∀ z, z ∉ y)”

def atom {k : Nat} : Language.Set.Rel k → SetTheorySemisentence k
  | .eq => “x y. ∃ u v, !normalForm u x ∧ !normalForm v y ∧ u = v”
  | .mem => “x y. ∃ u v, !normalForm u x ∧ !normalForm v y ∧ u ∈ v”

/-- All ambient points are representatives, and equality and membership
are read on their hereditary representatives. -/
def pull {ξ : Type} : {n : Nat} → SetTheorySemiformula ξ n → SetTheorySemiformula ξ n
  | _, .verum => .verum
  | _, .falsum => .falsum
  | _, .rel r ts => (Rew.embSubsts ts) ▹ atom r
  | _, .nrel r ts => ∼((Rew.embSubsts ts) ▹ atom r)
  | _, .and p q => pull p ⋏ pull q
  | _, .or p q => pull p ⋎ pull q
  | _, .all p => ∀¹ pull p
  | _, .exs p => ∃¹ pull p

def reader : OpenTuring.Arithmetic.Interpretation.Interp ℒₛₑₜ where
  mark := “e. ⊤”
  dom := “e x. ⊤”
  eq := pull omegaReader.eq
  lt := pull omegaReader.lt
  zero := pull omegaReader.zero
  one := pull omegaReader.one
  add := pull omegaReader.add
  mul := pull omegaReader.mul

variable {V : Type} [SetStructure V] [ZFWithoutFoundationWithTransitiveSupersets V]

noncomputable def emptyPoint : WFPart V :=
  ⟨(exists_wf_empty (M := V)).choose, (exists_wf_empty (M := V)).choose_spec.1⟩

noncomputable def project (x : V) : WFPart V := by
  classical
  exact if hx : IsWF x then ⟨x,hx⟩ else emptyPoint (V := V)

theorem project_surjective : Function.Surjective (project (V := V)) := by
  classical
  intro y
  refine ⟨y.val, ?_⟩
  change (if h : IsWF y.val then (⟨y.val,h⟩ : WFPart V) else emptyPoint (V := V)) = y
  exact (dite_eq_left y.property).trans (by cases y; rfl)

private theorem normalForm_eval (y x : V) :
    normalForm.Eval ![y,x] Empty.elim ↔ y = (project x).val := by
  have wf : ∀ a : V, wfSetFormula.Eval ![a] Empty.elim ↔ IsWF a := wfSetFormula_eval
  have empty : (∀ a : V, a ∉ y) ↔ y = (emptyPoint (V := V)).val := by
    constructor
    · intro h
      exact ZFWithoutFoundationWithTransitiveSupersets.ext _ _ fun a => ⟨fun z => (h a z).elim, fun z => ((exists_wf_empty (M := V)).choose_spec.2 a z).elim⟩
    · rintro rfl
      exact (exists_wf_empty (M := V)).choose_spec.2
  by_cases hx : IsWF x <;> simp [normalForm,wf,project,hx,empty]

private theorem atom_eval {k : Nat} (r : Language.Set.Rel k) (v : Fin k → V) :
    (atom r).Evalb v ↔ Tarski.Structure.rel (L := ℒₛₑₜ) r (project ∘ v) := by
  have norm : DefinedFunction (fun w : Fin 1 → V => (project (w 0)).val) normalForm :=
    .mk fun w => by rw [Matrix.fun_eq_vec_two w]; exact normalForm_eval _ _
  cases r
  · change _ ↔ project (v 0) = project (v 1)
    simp only [atom, Semiformula.Evalb.eq_1] at *
    simp [norm.iff]
    exact ⟨Subtype.ext, congrArg Subtype.val⟩
  · change _ ↔ (project (v 0)).val ∈ (project (v 1)).val
    simp [atom,norm.iff]

private theorem term_project {ξ : Type} {n : Nat} (t : SetTheorySemiterm ξ n) (b : Fin n → V) (v : ξ → V) :
    project (t.val b v) = t.val (project ∘ b) (project ∘ v) := by
  cases t with
  | bvar | fvar => rfl
  | func f _ => nomatch f

theorem pull_eval {ξ : Type} {n : Nat} (φ : SetTheorySemiformula ξ n) (b : Fin n → V) (v : ξ → V) :
    (pull φ).Eval b v ↔ φ.Eval (project ∘ b) (project ∘ v) := by
  induction φ with
  | verum | falsum => rfl
  | rel r ts =>
    rw [pull,Semiformula.eval_embSubsts]
    apply (atom_eval r _).trans
    simp only [Semiformula.eval_rel,Function.comp_def,term_project]
  | nrel r ts =>
    rw [pull,LogicalConnective.HomClass.map_neg,LogicalConnective.Prop.neg_eq,Semiformula.eval_nrel]
    apply not_congr
    rw [Semiformula.eval_embSubsts]
    apply (atom_eval r _).trans
    simp only [Function.comp_def,term_project]
  | and p q hp hq => exact and_congr (hp b) (hq b)
  | or p q hp hq => exact or_congr (hp b) (hq b)
  | all p ih =>
    change (∀ a : V, (pull p).Eval (a :> b) v) ↔ ∀ a : WFPart V, p.Eval (a :> _) _
    simp only [ih, Matrix.comp_vecCons'']
    refine ⟨fun h y => ?_, fun h x => h (project x)⟩
    obtain ⟨x,rfl⟩ := project_surjective y
    exact h x
  | exs p ih =>
    change (∃ a : V, (pull p).Eval (a :> b) v) ↔ ∃ a : WFPart V, p.Eval (a :> _) _
    simp only [ih, Matrix.comp_vecCons'']
    refine ⟨fun ⟨x,h⟩ => ⟨project x,h⟩, ?_⟩
    rintro ⟨y,h⟩
    obtain ⟨x,rfl⟩ := project_surjective y
    exact ⟨x,h⟩

theorem pull_evalb {n : Nat} (φ : SetTheorySemisentence n) (b : Fin n → V) :
    (pull φ).Evalb b ↔ φ.Evalb (project ∘ b) := by
  simpa only [Semiformula.Evalb.eq_1, Empty.eq_elim] using pull_eval φ b Empty.elim



noncomputable abbrev number (x : V) : arithmeticTranslation.Model (WFPart V) := projectOmega (project x)

theorem reads (e : V) : Reads reader e (number) := by
  have previous := omegaReader_reads (project e)
  refine ⟨previous.surj.comp (project_surjective), fun x => by simp [reader],
    fun x y => ?_, fun x y => ?_, fun x => ?_, fun x => ?_, fun a b y => ?_, fun a b y => ?_⟩
  · change (pull omegaReader.eq).Evalb _ ↔ _
    rw [pull_evalb]
    simpa only [Matrix.comp_vecCons'', Matrix.empty_eq,number] using previous.eq (project x) (project y)
  · change (pull omegaReader.lt).Evalb _ ↔ _
    rw [pull_evalb]
    simpa only [Matrix.comp_vecCons'', Matrix.empty_eq,number] using previous.lt (project x) (project y)
  · change (pull omegaReader.zero).Evalb _ ↔ _
    rw [pull_evalb]
    simpa only [Matrix.comp_vecCons'', Matrix.empty_eq,number] using previous.zero (project x)
  · change (pull omegaReader.one).Evalb _ ↔ _
    rw [pull_evalb]
    simpa only [Matrix.comp_vecCons'', Matrix.empty_eq,number] using previous.one (project x)
  · change (pull omegaReader.add).Evalb _ ↔ _
    rw [pull_evalb]
    simpa only [Matrix.comp_vecCons'', Matrix.empty_eq,number] using previous.add (project a) (project b) (project y)
  · change (pull omegaReader.mul).Evalb _ ↔ _
    rw [pull_evalb]
    simpa only [Matrix.comp_vecCons'', Matrix.empty_eq,number] using previous.mul (project a) (project b) (project y)

end OpenTuring.OmegaInterpretation.WellFoundedReader
