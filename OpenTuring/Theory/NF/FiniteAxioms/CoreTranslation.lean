module
public import OpenTuring.Theory.NF.FiniteAxioms.CoreSatisfaction
public import OpenTuring.Theory.NF.FiniteAxioms.MembershipTranslation

/-! Exact membership reading on the pure NF equality quotient. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms
open FFL FFL.FirstOrder
open OpenTuring.Logic.Membership

def CoreLaws.quotientReading {A : Type u} {s : Signature A} (core : CoreLaws s) :
    PredicateEmbedding.QuotientReading (structureOf s) RelationSymbol.equal RelationSymbol.member core.membership where
  map := core.inj
  surjective := core.representative
  equal_spec := fun _ _ => core.inj_eq.symm
  member_spec := fun _ _ => Iff.rfl

theorem translate_eval {A : Type u} {s : Signature A} (core : CoreLaws s)
    (p : OpenTuring.Logic.Membership.Sentence) :
    @Semiformula.Evalb language A 0 (structureOf s) ![] (translate p) ↔
      p.formula.evalScoped core.membership p.bound Fin.elim0 := by
  have result := core.quotientReading.eval_embed p.formula p.bound (![] : Fin 0 → A)
  have empty : (fun i : Fin 0 => core.quotientReading.map ((![] : Fin 0 → A) i)) = Fin.elim0 :=
    funext (fun i => Fin.elim0 i)
  rw [empty] at result
  exact result

/-- The same syntax translation applies to pure NF using only the core clauses. -/
theorem translate_valid_of_nf_derives {A : Type u} {s : Signature A}
    (satisfies : CoreSatisfies s) (p : OpenTuring.Logic.Membership.Sentence)
    (proved : OpenTuring.Theory.NF.Axiom.Derives p.formula) :
    @Semiformula.Evalb language A 0 (structureOf s) ![] (translate p) := by
  let core := (coreSatisfies_iff_laws s).mp satisfies
  apply (translate_eval core p).mpr
  have truth := Theory.provable_valid core.membership core.nfModel.assignmentValid proved
    (fun _ => core.inj s.zero)
  exact (p.formula.evalScoped_iff_eval core.membership p.bound Fin.elim0
    (fun _ => core.inj s.zero) (fun i => Fin.elim0 i)).mpr truth

end OpenTuring.Theory.NF.FiniteAxioms
