module
public import Foundation.FirstOrder.SetTheory.Basic.Misc
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Coding

@[expose] public section
namespace OpenTuring.SetTheory.CountableModels
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- One Skolem function for each existential matrix in the membership
language. Terms in these symbols code the countable elementary hull. -/
def skolem : Language := ⟨fun n => SetTheorySemisentence (n + 1), fun _ => Empty⟩
private noncomputable instance : skolem.Encodable := ⟨fun n => inferInstanceAs (Encodable (SetTheorySemisentence (n+1))),
  fun _ => inferInstanceAs (Encodable Empty)⟩

variable (V : Type) [SetStructure V] [Nonempty V]

private noncomputable def witness {n : Nat} (φ : SetTheorySemisentence (n + 1)) (v : Fin n → V) : V := by
  classical
  exact if h : ∃ y, φ.Evalb (y :> v) then h.choose else Classical.arbitrary V

private theorem witness_spec {n : Nat} (φ : SetTheorySemisentence (n + 1)) (v : Fin n → V)
    (h : ∃ y, φ.Evalb (y :> v)) : φ.Evalb (witness V φ v :> v) := by
  simpa [witness,h] using h.choose_spec

@[instance_reducible] private noncomputable def labels : Tarski.Structure skolem V where
  func _ φ v := witness V φ v
  rel _ r := nomatch r

variable {A : Type} (points : A → V)

private noncomputable def evalTerm (t : Semiterm skolem A 0) : V :=
  t.val (s := labels V) ![] points

private noncomputable def Hull := Set.range (evalTerm V points)
private instance : SetStructure (Hull V points) := ⟨fun x y => y.val ∈ x.val⟩
private instance [Nonempty A] : Nonempty (Hull V points) := ⟨⟨_, ⟨.fvar (Classical.arbitrary A),rfl⟩⟩⟩
private instance [Countable A] : Countable (Hull V points) := by
  let := Encodable.ofCountable A
  exact (Set.countable_range (evalTerm V points)).to_subtype

private theorem has_witness {n : Nat} (φ : SetTheorySemisentence (n + 1)) (v : Fin n → Hull V points)
    (h : ∃ y : V, φ.Evalb (y :> (Subtype.val ∘ v))) :
    ∃ x : Hull V points, φ.Evalb (x.val :> (Subtype.val ∘ v)) := by
  let codes (i : Fin n) := (v i).property.choose
  let t : Semiterm skolem A 0 := .func φ codes
  have inputs : evalTerm V points ∘ codes = Subtype.val ∘ v := funext fun i => (v i).property.choose_spec
  have value : evalTerm V points t = witness V φ (Subtype.val ∘ v) := by
    change witness V φ (evalTerm V points ∘ codes) = _
    rw [inputs]
  exact ⟨⟨_,t,value⟩,witness_spec V φ _ h⟩

private theorem term_val {n : Nat} (t : SetTheorySemiterm Empty n) (v : Fin n → Hull V points) :
    (t.val v Empty.elim).val = t.val (Subtype.val ∘ v) Empty.elim := by
  cases t with
  | bvar => rfl
  | fvar x => nomatch x
  | func r _ => nomatch r

private theorem hull_eval {n : Nat} (φ : SetTheorySemisentence n) (v : Fin n → Hull V points) :
    φ.Evalb v ↔ φ.Evalb (Subtype.val ∘ v) := by
  induction φ with
  | verum | falsum => rfl
  | rel r ts =>
    cases r with
    | eq => exact Subtype.ext_iff.trans <| by simp only [term_val]; rfl
    | mem => change (ts 0 |>.val v Empty.elim).val ∈ (ts 1 |>.val v Empty.elim).val ↔ _; simp only [term_val]; rfl
  | nrel r ts =>
    apply not_congr
    cases r with
    | eq => exact Subtype.ext_iff.trans <| by simp only [term_val]; rfl
    | mem => change (ts 0 |>.val v Empty.elim).val ∈ (ts 1 |>.val v Empty.elim).val ↔ _; simp only [term_val]; rfl
  | and _ _ hp hq => exact and_congr (hp v) (hq v)
  | or _ _ hp hq => exact or_congr (hp v) (hq v)
  | exs p ih =>
    change (∃ x : Hull V points, p.Evalb (x :> v)) ↔ ∃ x : V, p.Evalb (x :> _)
    simp only [ih, Matrix.comp_vecCons'']
    exact ⟨fun ⟨x,h⟩ => ⟨x.val,h⟩,has_witness V points p v⟩
  | all p ih =>
    change (∀ x : Hull V points, p.Evalb (x :> v)) ↔ ∀ x : V, p.Evalb (x :> _)
    simp only [ih, Matrix.comp_vecCons'']
    refine ⟨fun all x => ?_, fun all x => all x.val⟩
    by_contra fails
    have h : ∃ y : V, (∼p).Evalb (y :> (Subtype.val ∘ v)) := ⟨x,by simpa using fails⟩
    obtain ⟨y,failed⟩ := has_witness V points (∼p) v h
    have no : ¬p.Evalb (y.val :> (Subtype.val ∘ v)) := by simpa using failed
    exact no (all y)

private theorem hull_models [Nonempty A] (φ : SetTheorySentence) : (Hull V points)↓[ℒₛₑₜ] ⊧ φ ↔ V↓[ℒₛₑₜ] ⊧ φ := by
  simpa [models_iff,Semiformula.Realize,← Semiformula.Evalb.eq_1,Matrix.empty_eq] using hull_eval V points φ ![]

/-- Downward Löwenheim–Skolem with designated parameters. Every named
point remains in the countable elementary substructure, including
nonstandard natural or ordinal parameters. -/
theorem elementary_with_parameters [Nonempty A] [Countable A] :
    ∃ (H : Type) (_st : SetStructure H) (_ : Nonempty H) (_ : Countable H) (e : H ↪ V) (named : A → H),
      (∀ i, e (named i) = points i) ∧ ∀ {n : Nat} (φ : SetTheorySemisentence n) (v : Fin n → H),
        φ.Evalb v ↔ φ.Evalb (e ∘ v) := by
  let H := Hull V points
  let name (i : A) : H := ⟨points i,.fvar i,rfl⟩
  exact ⟨H,inferInstance,inferInstance,inferInstance,⟨Subtype.val,Subtype.val_injective⟩,name,fun _ => rfl,hull_eval V points⟩

/-- Countable standard-membership structures suffice for Foundation's
set-theoretic completeness theorem. -/
theorem complete (T : SetTheory) [𝗘𝗤 ℒₛₑₜ ⪯ T] (φ : SetTheorySentence)
    (h : ∀ (M : Type) [SetStructure M] [Nonempty M] [Countable M] [M↓[ℒₛₑₜ] ⊧* T], M↓[ℒₛₑₜ] ⊧ φ) :
    T ⊢ φ := by
  apply SetTheory.complete.{0}
  intro M _ _ model
  let points : Unit → M := fun _ => Classical.arbitrary M
  let : (Hull M points)↓[ℒₛₑₜ] ⊧* T := ⟨fun p member => (hull_models M points p).mpr (model.models_set member)⟩
  exact (hull_models M points φ).mp (h (Hull M points))

/-- Transport a proof of a negation by preserving the positive sentence in models.
The source model only needs to be countable, and the target can use a different
domain. Both sentences are interpreted in their respective internal models. -/
theorem transfer_negation {S T : SetTheory} [𝗘𝗤 ℒₛₑₜ ⪯ S]
    {p q : SetTheorySentence}
    (preserves : ∀ (M : Type) [SetStructure M] [Nonempty M] [Countable M]
      [M↓[ℒₛₑₜ] ⊧* S], M↓[ℒₛₑₜ] ⊧ p →
        ∃ (N : Type) (_ : Nonempty N) (s : SetStructure N),
          letI := s
          N↓[ℒₛₑₜ] ⊧* T ∧ N↓[ℒₛₑₜ] ⊧ q)
    (h : T ⊢ ∼q) : S ⊢ ∼p := by
  apply complete
  intro M _ _ _ _
  have negate (V : Type) [SetStructure V] [Nonempty V] (φ : SetTheorySentence) :
      V↓[ℒₛₑₜ] ⊧ ∼φ ↔ ¬ V↓[ℒₛₑₜ] ⊧ φ := by
    simp only [models_iff, Semiformula.Realize, LogicalConnective.HomClass.map_neg,
      LogicalConnective.Prop.neg_eq]
  apply (negate M p).mpr
  intro yes
  obtain ⟨N, inhabited, structureN, model, witness⟩ := preserves M yes
  let := inhabited
  let := structureN
  exact (negate N q).mp (models_of_provable model h) witness

end OpenTuring.SetTheory.CountableModels
