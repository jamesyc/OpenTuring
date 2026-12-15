module
public import OpenTuring.Theory.NF.FinitePresentation.Completeness
public import OpenTuring.Theory.NF.CantorianSets

/-! The optional CS extension of the finite membership presentation.
The pure presentation and its completeness theorem do not depend on this file.
-/
@[expose] public section
namespace OpenTuring.Theory.NF.FinitePresentation
open OpenTuring.Logic.Membership
open OpenTuring.SetTheory

def withCS : Theory := Cantorian.withAxiom Axiom

def axiomsWithCS : List Formula := axioms ++ [Cantorian.axiomSentence.formula]

theorem withCS_iff_mem {p : Formula} : withCS p ↔ p ∈ axiomsWithCS := by
  simp [withCS,Cantorian.withAxiom,OpenTuring.Logic.AxiomSet.adjoin,OpenTuring.Logic.AxiomSet.extend,axiomsWithCS,Axiom]

theorem length_axiomsWithCS : axiomsWithCS.length = 17 := rfl

theorem withCS_closed {p : Formula} (h : withCS p) : Closed p :=
  Cantorian.withAxiom_closed (fun _ => closed) h

theorem withCS_equalityDerivations : Theory.EqualityDerivations withCS :=
  equalityDerivations.mono (fun _ => Or.inl)

theorem withCS_sub_nf {p : Formula} (h : withCS p) : NF.withCS p :=
  h.elim (fun h => .inl (sub_nf h)) Or.inr

theorem csModel_iff {V : Type u} (E : V → V → Prop) :
    NF.CSModel E ↔ Nonempty V ∧ Theory.AssignmentValid withCS E := by
  constructor
  · intro model
    exact ⟨model.nonempty,
      (Cantorian.assignmentValid_withAxiom_iff Axiom E model.nonempty).mpr
        ⟨valid_of_nf model.toSetModel,model.cantorianSets⟩⟩
  · rintro ⟨inhabited,valid⟩
    obtain ⟨ordinary,cs⟩ := (Cantorian.assignmentValid_withAxiom_iff Axiom E inhabited).mp valid
    exact ⟨setModel inhabited ordinary,cs⟩

theorem withCS_complete {p : Formula} (bound : Closed p)
    (valid : ∀ (V : Type) (E : V → V → Prop), NF.CSModel E →
      ∀ env : Nat → V, eval E p env) : Theory.Derives withCS p :=
  Theory.complete withCS (fun _ => withCS_closed) withCS_equalityDerivations bound
    (fun V E inhabited axioms => valid V E ((csModel_iff E).mpr ⟨inhabited,axioms⟩))

/-- Ordinary NF+CS derivations of the exact same closed membership sentence
transfer to the fixed seventeen-sentence presentation. -/
theorem withCS_of_nf {p : Formula} (bound : Closed p) (proof : Theory.Derives NF.withCS p) :
    Theory.Derives withCS p :=
  withCS_complete bound (fun _ E model => Theory.provable_valid E
    (NF.csModel_iff_assignmentValid.mp model).2 proof)

theorem withCS_to_nf {p : Formula} (proof : Theory.Derives withCS p) :
    Theory.Derives NF.withCS p := proof.mono (fun _ => withCS_sub_nf)

theorem withCS_derives_iff {p : Formula} (bound : Closed p) :
    Theory.Derives withCS p ↔ Theory.Derives NF.withCS p :=
  ⟨withCS_to_nf,withCS_of_nf bound⟩

theorem withCS_consistent_iff : Theory.Consistent withCS ↔ Theory.Consistent NF.withCS :=
  not_congr (withCS_derives_iff (p := .bot) trivial)

end OpenTuring.Theory.NF.FinitePresentation
