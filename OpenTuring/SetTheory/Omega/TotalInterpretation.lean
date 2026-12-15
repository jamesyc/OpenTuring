module
public import OpenTuring.Arithmetic.Interpretation.SetModelFacts
public import OpenTuring.SetTheory.Omega.ModelStructure
public import OpenTuring.Arithmetic.Interpretation.StandardSemantics
public import OpenTuring.Arithmetic.Interpretation.StandardAxioms
public import OpenTuring.Arithmetic.Interpretation.Facts
public import OpenTuring.FirstOrder.MembershipLanguage

@[expose] public section

namespace OpenTuring.OmegaInterpretation.Total

open OpenTuring.FirstOrder (DirectTranslation)
open OpenTuring.Arithmetic.Interpretation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory FFL.Entailment

/-- The graph of the total retraction onto the model's natural numbers. -/
def projectGraph : Semisentence ℒₛₑₜ 2 :=
  “x y. (!domain x ∧ y = x) ∨ (¬!domain x ∧ !zeroGraph y)”

def oneGraph : Semisentence ℒₛₑₜ 1 := arithmeticFuncGraph Language.ORing.Func.one
def addGraph : Semisentence ℒₛₑₜ 3 := arithmeticFuncGraph Language.ORing.Func.add
def mulGraph : Semisentence ℒₛₑₜ 3 := arithmeticFuncGraph Language.ORing.Func.mul

/-- Read arithmetic on the ambient set model through the total retraction. -/
def interp : Interp ℒₛₑₜ where
  mark := “e. ⊤”
  dom := “e x. ⊤”
  eq := “e x y. ∃ a, ∃ b, !projectGraph x a ∧ !projectGraph y b ∧ a = b”
  lt := “e x y. ∃ a, ∃ b, !projectGraph x a ∧ !projectGraph y b ∧ a ∈ b”
  zero := “e y. ∃ a, !projectGraph y a ∧ !zeroGraph a”
  one := “e y. ∃ a, !projectGraph y a ∧ !oneGraph a”
  add := “e x y z. ∃ a, ∃ b, ∃ c, !projectGraph x a ∧ !projectGraph y b ∧ !projectGraph z c ∧ !addGraph c a b”
  mul := “e x y z. ∃ a, ∃ b, ∃ c, !projectGraph x a ∧ !projectGraph y b ∧ !projectGraph z c ∧ !mulGraph c a b”

section Model
variable {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "A" => arithmeticTranslation.Model V

theorem dom_of_mem {x : V} (hx : x ∈ (ω : V)) : arithmeticTranslation.Dom x := by
  simpa [DirectTranslation.Dom, arithmeticTranslation, Semiformula.Operator.val] using hx

noncomputable def project (x : V) : A :=
  open Classical in
  if hx : x ∈ (ω : V) then ⟨x, dom_of_mem hx⟩ else 0

@[simp] theorem project_val (x : A) : project x.val = x := by
  exact DirectTranslation.Model.ext (by simp [project, model_mem_omega x])

private theorem projectGraph_eval (x y : V) :
    V ⊧/![x,y] projectGraph ↔ y = (project x).val := by
  classical
  by_cases hx : x ∈ (ω : V) <;> simp [projectGraph, project, hx, zero_def]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem model_eq_iff (x y : A) : x = y ↔ x.val = y.val :=
  ⟨fun h => h ▸ rfl, DirectTranslation.Model.ext⟩

private theorem oneGraph_eval (z : V) : V ⊧/![z] oneGraph ↔ z = (1 : V) := by
  simp [oneGraph, arithmeticFuncGraph, one_def', succ]

theorem reads (e : V) : Reads interp e (project (V := V)) where
  surj x := ⟨x.val, project_val x⟩
  dom x := by simp [interp]
  eq x y := by simp [interp, projectGraph_eval]
  lt x y := by simp [interp, projectGraph_eval, lt_iff_mem]
  zero y := by simp [interp, projectGraph_eval, -DirectTranslation.Model.val_inj_iff, model_eq_iff, zero_def]
  one y := by simp [interp, projectGraph_eval, oneGraph_eval, -DirectTranslation.Model.val_inj_iff, model_eq_iff]
  add x y z := by
    simp [interp, projectGraph_eval, -DirectTranslation.Model.val_inj_iff, model_eq_iff, addGraph, arithmeticFuncGraph, add_graph_defined.iff, eq_comm]
  mul x y z := by
    simp [interp, projectGraph_eval, -DirectTranslation.Model.val_inj_iff, model_eq_iff, mulGraph, arithmeticFuncGraph, mul_graph_defined.iff, eq_comm]

end Model

private theorem kaxP_shift (σ : Sentence ℒₒᵣ) :
    Bootstrapping.shift ℒₛₑₜ (⌜kaxP interp σ⌝ : ℕ) = ⌜kaxP interp σ⌝ := by
  rw [quote_kaxP]
  apply kax_shift interp (Sentence.quote_isSemiformula₀ σ)
  rw [Sentence.quote_def, ← Semiformula.quote_shift]
  simp

theorem closed_kaxP (σ : Sentence ℒₒᵣ) : (kaxP interp σ).freeVariables = ∅ := by
  apply Semiformula.freeVariables_eq_empty_of_shift_eq
  apply (Semiformula.quote_inj_iff (V := ℕ)).mp
  rw [Semiformula.quote_shift]
  exact kaxP_shift σ

/-- The closed set-language translation of an arithmetic sentence. -/
noncomputable def kaxS (σ : Sentence ℒₒᵣ) : Sentence ℒₛₑₜ :=
  (kaxP interp σ).toEmpty (closed_kaxP σ)

theorem kaxS_spec (σ : Sentence ℒₒᵣ) : kaxP interp σ = Rewriting.emb (kaxS σ) :=
  (Semiformula.emb_toEmpty _ (closed_kaxP σ)).symm

theorem quote_kaxS (σ : Sentence ℒₒᵣ) : (⌜kaxS σ⌝ : ℕ) = kax interp (⌜σ⌝ : ℕ) := by
  rw [Sentence.quote_def, ← kaxS_spec, quote_kaxP]

theorem kaxS_iff {V : Type*} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (σ : Sentence ℒₒᵣ) :
    V↓[ℒₛₑₜ] ⊧ kaxS σ ↔
      (arithmeticTranslation.Model V)↓[ℒₒᵣ] ⊧ σ := by
  have changeSentence : V↓[ℒₛₑₜ] ⊧ kaxS σ ↔
      (kaxP interp σ).Eval ![] (fun _ => Classical.arbitrary V) := by
    rw [kaxS_spec, models_iff, Semiformula.eval_emb]
  rw [changeSentence]
  simp only [kaxP, Semiformula.eval_all, LogicalConnective.HomClass.map_or,
    LogicalConnective.HomClass.map_neg, GraphInputSemantics.eval_template]
  have marker : ∀ x : V, (fun i => Semiterm.val ![x] (fun _ => Classical.arbitrary V)
      ((![#0] : Fin 1 → Semiterm ℒₛₑₜ ℕ 1) i)) = ![x] := by
    intro x
    funext i
    rw [Fin.fin_one_eq_zero i]
    rfl
  simp only [marker]
  have semantics (x : V) : V ⊧/![x] interp.mark := by simp [interp]
  simp only [semantics, LogicalConnective.Prop.neg_eq, not_true, LogicalConnective.Prop.or_eq, false_or]
  have reading (x : V) :
      (Jx interp #0 (Rew.castLE (by simp : 0 ≤ 1) ▹ (Rewriting.emb σ : Proposition ℒₒᵣ))).Eval
        ![x] (fun _ => Classical.arbitrary V) ↔
      (arithmeticTranslation.Model V)↓[ℒₒᵣ] ⊧ σ := by
    rw [eval_Jx (reads x) _ (#0) ![x] _ (by simp)]
    simp [models_iff, Semiformula.eval_castLE, Semiformula.eval_emb, Matrix.empty_eq]
  simp only [reading, forall_const]

theorem provable_kaxS {σ : Sentence ℒₒᵣ}
    (h : (𝗭𝗙 : SetTheory) ⊢ arithmeticTranslation.translate σ) :
    (𝗭𝗙 : SetTheory) ⊢ kaxS σ := by
  apply SetTheory.complete.{0}
  intro V _ _ _
  rw [kaxS_iff]
  have sound := models_of_provable (inferInstance : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙) h
  have semantic := DirectTranslation.Model.translate_iff (π := arithmeticTranslation) (M := V) (σ := σ)
  rw [interpreted_structure_eq_standard (V := V)] at semantic
  exact semantic.mp sound

private lemma of_zf_models {φ : Sentence ℒₛₑₜ}
    (h : ∀ (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙], V↓[ℒₛₑₜ] ⊧ φ) :
    (𝗭𝗙 : SetTheory) ⊢ φ := by
  apply SetTheory.complete.{0}
  exact h

/-- Any theory proving the ZF consequences proves the interpretation facts. -/
theorem interpFacts {U : SetTheory}
    (liftZF : ∀ {φ : Sentence ℒₛₑₜ}, (𝗭𝗙 : SetTheory) ⊢ φ → U ⊢ φ) :
    InterpFacts interp U := by
  refine (facts_of_total_readings interp 𝗭𝗙 ?_).map liftZF
  intro V _ _ _
  exact ⟨arithmeticTranslation.Model V, inferInstance, project (V := V), reads (V := V)⟩

theorem markAx_zf : (𝗭𝗙 : SetTheory) ⊢ (∃¹ interp.mark : Sentence ℒₛₑₜ) := by
  apply of_zf_models
  intro V _ _ _
  simp [models_iff, interp]

end OpenTuring.OmegaInterpretation.Total
