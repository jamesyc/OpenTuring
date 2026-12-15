module
public import OpenTuring.Theory.NF.FiniteAxioms.NativeCompiler
public import OpenTuring.Theory.NF.FiniteAxioms.Derivations

/-! The explicit comprehension witness also has an actual closed defining
sentence in the literal finite language. Its external LK derivability follows
from the checked native interpretation and the existing completeness theorem.
This does not assert internal correctness of a proof-search procedure. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.TermCompilation
open FFL FFL.FirstOrder

def witnessBody (type : Int) (types : List Int) (p : TypeAnnotatedFormula)
    (checked : p.check (type::types) = true) : Semisentence language (types.length+1) :=
  Semiformula.rel RelationSymbol.member ![.bvar 0,Rew.bShift (witness type types p)] 🡘
    OpenTuring.Logic.Membership.PredicateEmbedding.embed RelationSymbol.equal RelationSymbol.member
      p.formula (by simpa using (p.sound (type::types) checked).1)

def witnessSentence (type : Int) (types : List Int) (p : TypeAnnotatedFormula)
    (checked : p.check (type::types) = true) : Sentence language :=
  ∀¹* witnessBody type types p checked

theorem witnessBody_valid {A : Type u} {s : Signature A} (laws : CoreLaws s)
    (type : Int) (types : List Int) (p : TypeAnnotatedFormula)
    (checked : p.check (type::types) = true) (values : Fin (types.length+1) → A) :
    @Semiformula.Evalb language A (types.length+1) (structureOf s) values
      (witnessBody type types p checked) := by
  let tail : Fin types.length → A := fun i => values i.succ
  have eta : Fin.cases (values 0) tail = values := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  have reading := NativeTerms.witness_spec laws type types p checked tail (values 0)
  rw [eta] at reading
  have atomic : @Semiformula.Evalb language A (types.length+1) (structureOf s) values
      (.rel RelationSymbol.member ![.bvar 0,Rew.bShift (witness type types p)]) ↔
      s.member (values 0) ((witness type types p).val (s := structureOf s) tail Empty.elim) := by
    change s.member (values 0) ((Rew.bShift (witness type types p)).val
      (s := structureOf s) values Empty.elim) ↔ _
    have shifted := Semiterm.val_bShift (s := structureOf s) (b := tail) (f := Empty.elim)
      (values 0) (witness type types p)
    have vectorEta : (values 0 :> tail) = values := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [vectorEta] at shifted
    rw [shifted]
  unfold witnessBody
  rw [LogicalConnective.HomClass.map_iff,LogicalConnective.Prop.iff_eq]
  exact atomic.trans reading

theorem witnessSentence_valid {A : Type u} {s : Signature A} (laws : CoreLaws s)
    (type : Int) (types : List Int) (p : TypeAnnotatedFormula)
    (checked : p.check (type::types) = true) :
    @Semiformula.Evalb language A 0 (structureOf s) ![] (witnessSentence type types p checked) :=
  Semiformula.eval_allClosure.mpr (witnessBody_valid laws type types p checked)

theorem witnessSentence_consequence (type : Int) (types : List Int) (p : TypeAnnotatedFormula)
    (checked : p.check (type::types) = true) : coreTheory ⊨ witnessSentence type types p checked := by
  apply consequence_iff.mpr
  intro A inhabited ambient modeled
  let s := signatureOf ambient
  have equal : structureOf s = ambient := structureOf_signatureOf ambient
  have satisfies : CoreSatisfies s := by
    apply (coreSatisfies_iff_models s).mpr
    rw [← equal] at modeled
    exact modeled
  have truth := witnessSentence_valid ((coreSatisfies_iff_laws s).mp satisfies) type types p checked
  change @Semiformula.Evalb language A 0 ambient ![] (witnessSentence type types p checked)
  rw [← equal]
  exact truth

theorem witnessSentence_derivable (type : Int) (types : List Int) (p : TypeAnnotatedFormula)
    (checked : p.check (type::types) = true) : coreTheory ⊢ witnessSentence type types p checked :=
  Theory.Proof.small_complete (witnessSentence_consequence type types p checked)

end OpenTuring.Theory.NF.FiniteAxioms.TermCompilation
