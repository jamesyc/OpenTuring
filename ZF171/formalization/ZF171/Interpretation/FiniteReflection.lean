module
public import OpenTuring.Theory.ZF.Independence.Interpretation.MarkedQuotient
public import ZF171.Interpretation.ORearZF
public import OpenTuring.Theory.ZF.Foundation.Models.ProofEquivalence

open OpenTuring.Logic.Membership

/-!
# Finite proof transfer for the ordinary set language

Every standard ordinary-ZF derivation gives a finite Foundation sequent
proof of the translated sentence from the five O'Rear axiom families and
equality. The translation restricts quantifiers to O'Rear's cumulative
stages and then uses the marked quotient and well-founded-part formulas
from James Chang's ZF180 `MarkedQuotient` and `Relativization` modules.

The output type is `Theory.Proof` from Foundation's sequent calculus. The
construction uses external first-order completeness for standard formulas
and proofs. An internal translation of arbitrary Hilbert proof codes is a
separate assertion.
-/

@[expose] public section
namespace ZF171.HullInterpretation.FiniteReflection
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.ClassicalProof.Named
open OpenTuring.Theory.ZF.ORear OpenTuring.Calculus.ORear
open OpenTuring.Theory.ZF

/-- Replace named binders by de Bruijn indices in the target formula. -/
def toSource (labels : Nat → Nat) : FOFormula → Formula
  | .bot => .bot
  | .eq i j => .eq (labels i) (labels j)
  | .mem i j => .mem (labels i) (labels j)
  | .imp p q => .imp (toSource labels p) (toSource labels q)
  | .all i p => .all (toSource (Function.update (Nat.succ ∘ labels) i 0) p)

/-- Evaluation agrees pointwise, even when source variable names repeat at
different quantifier depths. -/
theorem toSource_eval {V : Type u} (E : V → V → Prop) (s : Nat → V)
    (p : FOFormula) (labels : Nat → Nat) :
    eval E (toSource labels p) s ↔ Holds E (s ∘ labels) p := by
  induction p generalizing s labels with
  | bot | eq | mem => rfl
  | imp p q ih₁ ih₂ => exact imp_congr (ih₁ s labels) (ih₂ s labels)
  | all i p ih =>
    change (∀ v, eval E (toSource (Function.update (Nat.succ ∘ labels) i 0) p)
        (pushValue s v)) ↔ _
    apply forall_congr'
    intro v
    rw [ih]
    apply Iff.of_eq
    congr 1
    funext j
    by_cases eqn : j = i
    · simp [eqn, pushValue]
    · simp [Function.update_of_ne eqn, pushValue]

/-- Universally close the formula after translating its named variables. -/
def sentence (p : FOFormula) : Sentence ℒₛₑₜ :=
  (OpenTuring.Logic.Membership.Foundation.ofSource 0 (toSource id p)).univCl

theorem models_sentence {V : Type u} [SetStructure V] [Nonempty V] (p : FOFormula) :
    V↓[ℒₛₑₜ] ⊧ sentence p ↔ ∀ s : Nat → V, Holds (fun x y : V => x ∈ y) s p := by
  rw [sentence, models_iff_proposition]
  apply forall_congr'
  intro s
  exact (OpenTuring.Logic.Membership.Foundation.certificate_ofSource_eval (toSource id p) 0 ![] s).trans
    (toSource_eval _ s p id)

/-- Ordinary first-order presentation of O'Rear’s five axiom families. -/
def oRearTheory : SetTheory := 𝗘𝗤 ℒₛₑₜ ∪ {θ | ∃ p, ZFAx p ∧ θ = sentence p}

instance : 𝗘𝗤 ℒₛₑₜ ⪯ oRearTheory :=
  Entailment.WeakerThan.ofSubset (fun _ h => Or.inl h)

/-- Standard-equality models of the sequent theory are exactly the
structures satisfying O'Rear's structured axioms. -/
theorem models_iff {V : Type u} [SetStructure V] [Nonempty V] :
    V↓[ℒₛₑₜ] ⊧* oRearTheory ↔ ORear.Model (fun x y : V => x ∈ y) := by
  constructor
  · intro h p hp s
    exact (models_sentence p).mp (h.models _ (Or.inr ⟨p, hp, rfl⟩)) s
  · intro M
    constructor
    intro θ h
    rcases h with h | ⟨p,hp,rfl⟩
    · exact Theory.models V (𝗘𝗤 ℒₛₑₜ) h
    · exact (models_sentence p).mpr (M p hp)

/-- Completeness returns a genuine finite sequent derivation from the
translated O'Rear axioms. Only finite external deduction is asserted. -/
theorem refutation_of_ordinary_refutation (hZF : Provable .bot) :
    Nonempty (Theory.Proof oRearTheory ⊥) := by
  apply SetTheory.complete.{0}
  intro V _ _ hM
  have o := models_iff.mp hM
  obtain ⟨W, E, nonemptyW, ordinary⟩ := ORear.ordinary_model_of_orear _ o
  exact False.elim (OpenTuring.Logic.Membership.Theory.provable_valid E ordinary hZF (fun _ => nonemptyW.some))

/-- A separate finite certificate records exactly which assumptions of the
O'Rear presentation are used and contains the actual pure-logic sequent
derivation, with no membership in an infinite theory left implicit. -/
theorem finite_refutation (hZF : Provable .bot) :
    ∃ Γ : Multiset (Sentence ℒₛₑₜ),
      (∀ θ ∈ Γ, θ ∈ 𝗘𝗤 ℒₛₑₜ ∨ ∃ p, ZFAx p ∧ θ = sentence p) ∧
      Nonempty (OneSidedLK.Pullback LK.Derivation Rewriting.emb (⦃(⊥ : Sentence ℒₛₑₜ)⦄ + ∼Γ)) := by
  obtain ⟨d⟩ := refutation_of_ordinary_refutation hZF
  exact ⟨d.axioms, d.axioms_mem, ⟨d.derivation⟩⟩

open OpenTuring.GateModel OpenTuring.Independence OpenTuring.FirstOrder.MembershipInterpretation

def stageSentence : Semisentence ℒₛₑₜ 1 :=
  “x. ∃ h, ((∀ s, (∀ z, z ∈ s → z ∈ h) → (∃ z, z ∈ s) →
          ∃ m, m ∈ s ∧ ∀ z, z ∈ s → z ∉ m) ∧
      ∀ s, s ∈ h → ∀ w, (w ∈ s ↔ ∃ t, t ∈ h ∧ t ∈ s ∧ ∀ z, z ∈ w → z ∈ t)) ∧
    ∃ s, s ∈ h ∧ x ∈ s”

private theorem stage_eval {V : Type u} [SetStructure V] (x : V) :
    V ⊧/![x] stageSentence ↔ ORear.WF (fun a b : V => a ∈ b) x := by
  simp [stageSentence, ORear.WF,
    ORear.Hierarchy, ORear.RegularOn, ORear.Sub]

def dStage : Description 0 := ⟨stageSentence, “x y. x ∈ y”, “x y. x = y”⟩

private noncomputable def stageProjection {V : Type u} [SetStructure V]
    [Nonempty (ORear.Part (fun a b : V => a ∈ b))] (x : V) :
    ORear.Part (fun a b : V => a ∈ b) := by
  classical
  exact if h : ORear.WF (fun a b : V => a ∈ b) x then ⟨x,h⟩ else Classical.ofNonempty

private theorem project_of_stage {V : Type u} [SetStructure V]
    [Nonempty (ORear.Part (fun a b : V => a ∈ b))] (x : V)
    (h : ORear.WF (fun a b : V => a ∈ b) x) : stageProjection x = ⟨x, h⟩ := by
  classical
  simp [stageProjection,h]

private theorem semantics_stage {V : Type u} [SetStructure V]
    [Nonempty (ORear.Part (fun a b : V => a ∈ b))] :
    Semantics dStage ![] (stageProjection (V := V)) where
  surj y := ⟨y.val, (stage_eval _).mpr y.property, project_of_stage _ y.property⟩
  mem x y hx hy := by
    rw [project_of_stage x ((stage_eval _).mp hx), project_of_stage y ((stage_eval _).mp hy)]
    simp [dStage]; rfl
  eq x y hx hy := by
    rw [project_of_stage x ((stage_eval _).mp hx), project_of_stage y ((stage_eval _).mp hy)]
    simp [dStage]

private theorem sentence_noParameters {M N : Type u} [SetStructure M] [SetStructure N]
    [Nonempty M] [Nonempty N] {D : Description 0} {π : M → N}
    (sem : Semantics D ![] π) (σ : Sentence ℒₛₑₜ) :
    M↓[ℒₛₑₜ] ⊧ translate D σ ↔ N↓[ℒₛₑₜ] ⊧ σ := by
  have h := eval_translate_noParameters sem σ (![] : Fin 0 → M) Empty.elim
    (fun i => Fin.elim0 i) (fun i => i.elim)
  change (translate D σ).Eval (![] : Fin 0 → M) Empty.elim ↔ σ.Eval (![] : Fin 0 → N) Empty.elim
  simpa only [Subsingleton.elim (π ∘ ![]) (![] : Fin 0 → N),
    Subsingleton.elim (π ∘ Empty.elim) (Empty.elim : Empty → N)] using h

private theorem sentence_oneParameter {M N : Type u} [SetStructure M] [SetStructure N]
    [Nonempty M] [Nonempty N] {D : Description 1} {e : M} {π : M → N}
    (sem : Semantics D ![e] π) (σ : Sentence ℒₛₑₜ) :
    M ⊧/![e] (translate D σ) ↔ N↓[ℒₛₑₜ] ⊧ σ := by
  have h := eval_translate_oneParameter sem σ (![] : Fin 0 → M) Empty.elim
    (fun i => Fin.elim0 i) (fun i => i.elim)
  have he : Fin.snoc (![] : Fin 0 → M) e = ![e] := by
    funext i; have hi : i = 0 := Fin.ext (by omega); rw [hi]; rfl
  change _ ↔ σ.Eval (![] : Fin 0 → N) Empty.elim
  simpa only [he,Subsingleton.elim (π ∘ ![]) (![] : Fin 0 → N),
    Subsingleton.elim (π ∘ Empty.elim) (Empty.elim : Empty → N)] using h

/-- The first-order sentence says that every empty marker in the stage
domain's indiscernibility quotient interprets the supplied closed formula
in its marked quotient's well-founded part. -/
def interpret (σ : Sentence ℒₛₑₜ) : Sentence ℒₛₑₜ :=
  translate dStage (translate dNQ (∀¹ (emptyF 🡒 translate dQ (translate dWF σ))))

/-- A standard ZF proof of any formula, open or closed, gives a finite
pure sequent proof of its explicit first-order translation from the five
O'Rear axiom families and equality. -/
theorem proof_transfer {p : Formula} (hZF : Provable p) :
    Nonempty (Theory.Proof oRearTheory
      (interpret (OpenTuring.Logic.Membership.Foundation.ofSource 0 p).univCl)) := by
  let σ := (OpenTuring.Logic.Membership.Foundation.ofSource 0 p).univCl
  have hσ : (𝗭𝗙 : SetTheory) ⊢ σ := OpenTuring.SetTheory.Representation.NDSemantics.source_proof_to_foundation hZF
  apply SetTheory.complete.{0}
  intro V _ _ hT
  let E := fun x y : V => x ∈ y
  have m : ORear.Model E := models_iff.mp hT
  let _ := ORear.part_nonempty E m
  let _ := ORear.part_gate E m
  let W := ORear.Part E
  let _ : GateHull (NQ (fun a b : W => a ∈ b)) := gateHull_of_ambient (ORear.part_gate E m)
  unfold interpret
  rw [sentence_noParameters (semantics_stage (V := V)), sentence_noParameters (sem_dNQ (W := W))]
  change ∀ (e : NQ (fun a b : W => a ∈ b)), _ 
  intro e
  change _ ⊧/![e] (emptyF 🡒 translate dQ (translate dWF σ))
  rw [LogicalConnective.HomClass.map_imply]
  intro empty
  have he : SetTheory.IsEmpty e := by simpa [emptyF, SetTheory.IsEmpty] using empty
  change (NQ (fun a b : W => a ∈ b)) ⊧/![e] (translate dQ (translate dWF σ))
  let _ : Nonempty (Q he) := ⟨Q.cls he e⟩
  rw [sentence_oneParameter (sem_dQ he), sentence_noParameters (sem_dWF he)]
  let _ : (WFPart (Q he))↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := gate_interprets_zf he
  exact models_of_provable inferInstance hσ

/-- The class of empty markers in the stage interpretation is inhabited.
Consequently the marker quantifier used by `interpret` has witnesses in
every model of the O'Rear presentation. -/
theorem marker_exists :
    oRearTheory ⊢ translate dStage (translate dNQ (∃¹ emptyF)) := by
  apply SetTheory.complete.{0}
  intro V _ _ hT
  let E := fun x y : V => x ∈ y
  have m : ORear.Model E := models_iff.mp hT
  let _ := ORear.part_nonempty E m
  let W := ORear.Part E
  rw [sentence_noParameters (semantics_stage (V := V)), sentence_noParameters (sem_dNQ (W := W))]
  obtain ⟨e, he⟩ := Foundation.contains_empty (ORear.part_models_cgb2 E m)
  change ∃ y : NQ (fun a b : W => a ∈ b), _
  refine ⟨cls _ e, ?_⟩
  have h := nq_isEmpty (mem := fun a b : W => a ∈ b) he
  change (NQ (fun a b : W => a ∈ b)) ⊧/![cls _ e] emptyF
  simpa [emptyF, SetTheory.IsEmpty] using h

end ZF171.HullInterpretation.FiniteReflection
