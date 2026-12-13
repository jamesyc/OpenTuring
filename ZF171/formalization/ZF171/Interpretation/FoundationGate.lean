module

public import ZF171.Interpretation.Gate
public import OpenTuring.Logic.Membership.Foundation.Semantics.ToSource
public import OpenTuring.SetTheory.GateModel.ZFModel
public import OpenTuring.Theory.ZF.FoundationModels

open OpenTuring.Logic.Membership

/-! A structured CGB2 model yields a full model of both Chang’s ordinary
ZF and Foundation ZF through the definable pointed-hull interpretation. -/
@[expose] public section
namespace ZF171.HullInterpretation.Foundation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory OpenTuring.Theory.ZF

open OpenTuring.Logic.Membership.Foundation (toSource toSource_eval)

variable {V : Type*} [SetStructure V]

theorem defRel_of_foundation [Nonempty V] {R : V → V → Prop} (h : ℒₛₑₜ-relation R) :
    DefRel (fun x y : V => x ∈ y) R := by
  classical
  obtain ⟨p,hp⟩ := h.definable
  let ps := p.freeVariables.toList
  let num : V → Nat := fun x => ps.idxOf x
  let params : Nat → V := fun i => ps[i]?.getD (Classical.choice ‹Nonempty V›)
  let q := Rew.rewriteMap num ▹ p
  refine ⟨toSource q, params, ?_⟩
  intro x y
  let v := pushValue (pushValue params y) x
  have fv : (fun j => v (2+j)) = params := by
    funext j
    change pushValue (pushValue params y) x (2+j) = params j
    rw [Nat.add_comm 2 j]
    rfl
  have eqv := (toSource_eval q v).symm
  rw [fv] at eqv
  apply eqv.trans
  rw [show q = Rew.rewriteMap num ▹ p from rfl, Semiformula.eval_rewriteMap]
  have same := Semiformula.eval_iff_of_funEqOn (s := inferInstance) (b := fun i : Fin 2 => v i.val)
    (f := fun a => params (num a)) (f' := id) p
  refine (same ?_).trans (hp (fun i : Fin 2 => v i.val))
  intro a ha
  have ha' : a ∈ ps := Finset.mem_toList.mpr ha
  change ps[ps.idxOf a]?.getD _ = a
  rw [List.getElem?_idxOf ha']
  rfl

open OpenTuring.ClassicalProof.Named OpenTuring.GateModel

section Models
variable {V : Type u} [SetStructure V] [Nonempty V]
variable (h : ∀ p, CGB2Ax p → ∀ s : Nat → V, Holds (fun x y : V => x ∈ y) s p)

include h

theorem gateHull : GateHull V := by
  refine ⟨fun R hR x y => ?_⟩
  exact ordinary_pointed_hulls h (defRel_of_foundation hR) x y

theorem contains_empty : ∃ e : V, SetTheory.IsEmpty e := by
  let s : V := Classical.choice ‹Nonempty V›
  have hD : DefRel (fun x y : V => x ∈ y) (fun _ _ => False) :=
    ⟨.bot, fun _ => s, fun _ _ => Iff.rfl⟩
  obtain ⟨C,_,hc⟩ := ordinary_witness_hulls h hD s
  exact ⟨C, fun z hz => (hc z hz).1.elim fun _ he => he⟩

/-- Every external membership structure satisfying the structured CGB2
axioms has an interpretation of Foundation's full first-order ZF. -/
theorem zf_model_of_cgb2 :
    ∃ (W : Type u) (S : SetStructure W) (ne : Nonempty W),
      (letI := ne; letI := S; W↓[ℒₛₑₜ] ⊧* 𝗭𝗙) := by
  let _ : GateHull V := gateHull h
  obtain ⟨e,he⟩ := contains_empty h
  refine ⟨WFPart (Q he),inferInstance,inferInstance,?_⟩
  exact gate_interprets_zf he

end Models

/-- The resulting model satisfies exactly the challenge's ordinary ZF
axioms, including arbitrary finite-parameter schema instances. -/
theorem challenge_model_of_cgb2 {V : Type} [SetStructure V] [Nonempty V]
    (mod : ∀ p, CGB2Ax p → ∀ s : Nat → V, Holds (fun x y : V => x ∈ y) s p) :
    ∃ (W : Type) (E : W → W → Prop), Nonempty W ∧ OpenTuring.Theory.ZF.Model E := by
  obtain ⟨W,S,ne,m⟩ := zf_model_of_cgb2 mod
  let _ : SetStructure W := S
  let _ : Nonempty W := ne
  let _ : W↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := m
  exact ⟨W, _ , ne, OpenTuring.SetTheory.Representation.NDSemantics.all_source_zf_axioms_valid W⟩

end ZF171.HullInterpretation.Foundation
