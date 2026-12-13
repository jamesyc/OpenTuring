module
public import OpenTuring.SetTheory.Coding.FormulaWords
public import OpenTuring.SetTheory.Coding.SetSequencePrepend
public import Foundation.FirstOrder.SetTheory.NaturalNumberRec

/-! The finite back-and-forth relations are actual sets, indexed by the
model's own natural numbers and acting on its own finite tuples. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords
namespace OpenTuring.SetTheory.Classes.TypeTower
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def Compatible (d s t : V) : Prop :=
  s ∈ tupleUniverse d ∧ t ∈ tupleUniverse d ∧ lh s = lh t

def Atomic (s t : V) : Prop :=
  ∀ i ∈ lh s, ∀ j ∈ lh s, znth s i ∈ znth s j ↔ znth t i ∈ znth t j

def Advance (d R s t : V) : Prop :=
  (∀ x ∈ d, ∃ y ∈ d, (⟨s ⁀' x,t ⁀' y⟩ₖ : V) ∈ R) ∧
  (∀ y ∈ d, ∃ x ∈ d, (⟨s ⁀' x,t ⁀' y⟩ₖ : V) ∈ R)

def compatibleDef : SetTheorySemisentence 3 :=
  “d s t. !tupleUniverseDef d s ∧ !tupleUniverseDef d t ∧ ∃ n, !lh.dfn n s ∧ !lh.dfn n t”
def atomicDef : SetTheorySemisentence 2 :=
  f“s t. ∀ n, !lh.dfn n s → ∀ i ∈ n, ∀ j ∈ n,
    (!znth.dfn s i ∈ !znth.dfn s j ↔ !znth.dfn t i ∈ !znth.dfn t j)”
def advanceDef : SetTheorySemisentence 4 :=
  f“d R s t. (∀ x ∈ d, ∃ y ∈ d, !kpair.dfn (!seqCons.dfn s x) (!seqCons.dfn t y) ∈ R) ∧
    (∀ y ∈ d, ∃ x ∈ d, !kpair.dfn (!seqCons.dfn s x) (!seqCons.dfn t y) ∈ R)”

theorem compatible_defines : Defined (fun v : Fin 3 → V => Compatible (v 0) (v 1) (v 2)) compatibleDef :=
  .mk fun v => by
    simp [compatibleDef,Compatible,tupleUniverse_defines.iff,lh.defined.iff]
theorem atomic_defines : Defined (fun v : Fin 2 → V => Atomic (v 0) (v 1)) atomicDef :=
  .mk fun v => by simp [atomicDef,Atomic,lh.defined.iff,znth.defined.iff]
theorem advance_defines : Defined (fun v : Fin 4 → V => Advance (v 0) (v 1) (v 2) (v 3)) advanceDef :=
  .mk fun v => by simp [advanceDef,Advance,kpair.defined.iff,seqCons.defined.iff]

instance compatible_defined : ℒₛₑₜ-relation₃[V] Compatible := compatible_defines.to_definable
instance atomic_defined : ℒₛₑₜ-relation[V] Atomic := atomic_defines.to_definable
instance advance_defined : Language.Definable ℒₛₑₜ (fun v : Fin 4 → V => Advance (v 0) (v 1) (v 2) (v 3)) :=
  advance_defines.to_definable

noncomputable def base (d : V) : V :=
  sep (tupleUniverse d ×ˢ tupleUniverse d)
    (fun p => ∃ s t, p = (⟨s,t⟩ₖ : V) ∧ Compatible d s t ∧ Atomic s t) (by definability)

noncomputable def next (d R : V) : V :=
  sep (tupleUniverse d ×ˢ tupleUniverse d)
    (fun p => ∃ s t, p = (⟨s,t⟩ₖ : V) ∧ Compatible d s t ∧ Advance d R s t) (by definability)

theorem mem_base (d p : V) : p ∈ base d ↔ ∃ s t, p = (⟨s,t⟩ₖ : V) ∧ Compatible d s t ∧ Atomic s t := by
  rw [base,mem_sep_iff]
  exact ⟨And.right,fun h => by obtain ⟨s,t,rfl,valid,atom⟩ := h; exact ⟨mem_prod_iff.mpr ⟨s,valid.1,t,valid.2.1,rfl⟩,s,t,rfl,valid,atom⟩⟩

theorem mem_next (d R p : V) : p ∈ next d R ↔ ∃ s t, p = (⟨s,t⟩ₖ : V) ∧ Compatible d s t ∧ Advance d R s t := by
  rw [next,mem_sep_iff]
  exact ⟨And.right,fun h => by obtain ⟨s,t,rfl,valid,adv⟩ := h; exact ⟨mem_prod_iff.mpr ⟨s,valid.1,t,valid.2.1,rfl⟩,s,t,rfl,valid,adv⟩⟩

def blueprint : NaturalNumberRec.Blueprint 1 where
  zero := “R d. ∀ p, p ∈ R ↔ ∃ s t, !kpair.dfn p s t ∧ !compatibleDef d s t ∧ !atomicDef s t”
  succ := “R old n d. ∀ p, p ∈ R ↔ ∃ s t, !kpair.dfn p s t ∧ !compatibleDef d s t ∧ !advanceDef d old s t”

noncomputable def iteration : NaturalNumberRec.Construction V blueprint where
  zero := fun v => base (v 0)
  succ := fun v _ R => next (v 0) R
  zero_defined := .mk fun v => by
    simp [blueprint,compatible_defines.iff,atomic_defines.iff,kpair.defined.iff,←mem_base,←mem_ext_iff]
  succ_defined := .mk fun v => by
    simp [blueprint,compatible_defines.iff,advance_defines.iff,kpair.defined.iff,←mem_next,←mem_ext_iff]

noncomputable def stage (d n : V) : V := iteration.result ![d] n

theorem stage_zero (d : V) : stage d 0 = base d := iteration.result_zero ![d]
theorem stage_succ (d : V) {n : V} (hn : n ∈ (ω : V)) : stage d (succ n) = next d (stage d n) :=
  iteration.result_succ ![d] hn

instance stage_defined (d : V) : ℒₛₑₜ-function₁ (stage d) := by
  let params : Fin 2 → (Fin 1 → V) → V := ![fun v => v 0,fun _ => d]
  have allDef := (iteration (V := V)).result_definable
  have args (i : Fin 2) : Language.DefinableFunction ℒₛₑₜ (params i) := by
    cases i using Fin.cases with
    | zero => dsimp [params]; definability
    | succ i => have eq : i = 0 := Subsingleton.elim _ _; subst i; dsimp [params]; definability
  have joined := Language.DefinableFunction.substitution (f := params) allDef args
  have rest (v : Fin 1 → V) : (fun i : Fin 1 => params i.succ v) = ![d] := by
    funext i
    have eq : i = 0 := Subsingleton.elim _ _
    subst i
    rfl
  change Language.DefinableFunction ℒₛₑₜ (fun v : Fin 1 → V => iteration.result ![d] (v 0))
  simpa only [rest,params,Matrix.cons_val_zero] using joined

def Same (d n s t : V) := (⟨s,t⟩ₖ : V) ∈ stage d n

instance same_defined (d : V) : ℒₛₑₜ-relation₃ (Same d) := by unfold Same; definability

theorem same_zero (d s t : V) : Same d 0 s t ↔ Compatible d s t ∧ Atomic s t := by
  rw [Same,stage_zero,mem_base]
  constructor
  · rintro ⟨a,b,eq,h⟩
    obtain ⟨rfl,rfl⟩ := kpair_inj eq
    exact h
  · exact fun h => ⟨s,t,rfl,h⟩

theorem same_succ (d : V) {n : V} (hn : n ∈ (ω : V)) (s t : V) :
    Same d (succ n) s t ↔ Compatible d s t ∧
      (∀ x ∈ d, ∃ y ∈ d, Same d n (s ⁀' x) (t ⁀' y)) ∧
      (∀ y ∈ d, ∃ x ∈ d, Same d n (s ⁀' x) (t ⁀' y)) := by
  rw [Same,stage_succ d hn,mem_next]
  constructor
  · rintro ⟨a,b,eq,h⟩
    obtain ⟨rfl,rfl⟩ := kpair_inj eq
    exact h
  · exact fun h => ⟨s,t,rfl,h⟩

theorem compatible_of_tuples {d s t n : V} (finite : n ∈ (ω : V)) (a : Tuple d s n) (b : Tuple d t n) :
    Compatible d s t := ⟨(mem_tupleUniverse d s).mpr ⟨a.1,a.2.1.symm ▸ finite,a.2.2⟩,
      (mem_tupleUniverse d t).mpr ⟨b.1,b.2.1.symm ▸ finite,b.2.2⟩,a.2.1.trans b.2.1.symm⟩

theorem Same.compatible {d n s t : V} (finite : n ∈ (ω : V)) (same : Same d n s t) : Compatible d s t := by
  rcases (cases_mem_succ_nat finite).2 n (mem_succ_self n) with zero|⟨k,kn,rfl⟩
  · subst n
    exact ((same_zero d s t).mp same).1
  · exact ((same_succ d (IsTransitive.ω.transitive _ finite _ kn) s t).mp same).1

theorem same_symmetric (d : V) : ∀ n ∈ (ω : V), ∀ s t, Same d n s t → Same d n t s := by
  apply naturalNumber_induction (fun n => ∀ s t, Same d n s t → Same d n t s) (by definability)
  · intro s t h
    obtain ⟨valid,atomic⟩ := (same_zero d s t).mp h
    apply (same_zero d t s).mpr
    exact ⟨⟨valid.2.1,valid.1,valid.2.2.symm⟩,fun i hi j hj =>
      (atomic i (valid.2.2.symm ▸ hi) j (valid.2.2.symm ▸ hj)).symm⟩
  · intro n hn ih s t h
    obtain ⟨valid,forth,back⟩ := (same_succ d hn s t).mp h
    apply (same_succ d hn t s).mpr
    refine ⟨⟨valid.2.1,valid.1,valid.2.2.symm⟩,?_,?_⟩
    · intro y yd
      obtain ⟨x,xd,matched⟩ := back y yd
      exact ⟨x,xd,ih _ _ matched⟩
    · intro x xd
      obtain ⟨y,yd,matched⟩ := forth x xd
      exact ⟨y,yd,ih _ _ matched⟩

end OpenTuring.SetTheory.Classes.TypeTower
