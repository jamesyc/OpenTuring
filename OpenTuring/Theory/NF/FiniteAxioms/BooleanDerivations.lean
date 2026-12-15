module
public import OpenTuring.Theory.NF.FiniteAxioms.CoreDerivations
public import OpenTuring.Theory.NF.FiniteAxioms.OperationSyntax

/-! Actual finite proof templates for the Boolean set operations.
Every derivation is assembled from displayed instances of m2--m5. The
templates speak about raw native terms, so they require no assumption that
all thirty-two functions descend to the equality quotient. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.BooleanDerivations
open FFL FFL.FirstOrder
open OpenTuring.FirstOrder CoreDerivations OperationSyntax

def singletonBody : Semisentence language 2 := member #1 (singleton #0) 🡘 equal #1 #0
def unorderedBody : Semisentence language 3 :=
  member #2 (unordered #1 #0) 🡘 (equal #2 #1 ⋎ equal #2 #0)
def intersectionBody : Semisentence language 3 :=
  member #2 (inter #1 #0) 🡘 (member #2 #1 ⋏ member #2 #0)
def complementBody : Semisentence language 2 := member #1 (compl #0) 🡘 ∼member #1 #0
def emptyBody : Semisentence language 1 := ∼member #0 emptySet
def universalBody : Semisentence language 1 := member #0 universal
def differenceBody : Semisentence language 3 :=
  member #2 (difference #1 #0) 🡘 (member #2 #1 ⋏ ∼member #2 #0)
def unionBody : Semisentence language 3 :=
  member #2 (union #1 #0) 🡘 (member #2 #1 ⋎ member #2 #0)

def singleton : coreTheory.Proof (∀¹* singletonBody) :=
  fromTemplate singletonBody [⟨.m2,![&0,&1,zero,zero]⟩]
    (fun _ => member &1 (OperationSyntax.singleton &0) 🡘 equal &1 &0)
    [.atom 0,.natom 0] (by
      simp [PropositionalTemplate.Formula.meaning,FiniteInstanceProof.sequent,
        QuantifierProof.openBody,singletonBody,member,equal,OperationSyntax.singleton,
        binary,zero,CoreInstance.toInstance,FiniteInstanceProof.Instance.opened,
        Syntax.coreBody,Syntax.memAtom,Syntax.eqAtom,Syntax.single,Syntax.f,Syntax.z,Syntax.x,Syntax.y])
    8 (by decide)

def unordered : coreTheory.Proof (∀¹* unorderedBody) :=
  fromTemplate unorderedBody [⟨.m3,![&1,&0,&2,zero]⟩]
    (fun _ => member &2 (OperationSyntax.unordered &1 &0) 🡘 (equal &2 &1 ⋎ equal &2 &0))
    [.atom 0,.natom 0] (by
      simp [PropositionalTemplate.Formula.meaning,FiniteInstanceProof.sequent,
        QuantifierProof.openBody,unorderedBody,member,equal,OperationSyntax.unordered,
        binary,zero,CoreInstance.toInstance,FiniteInstanceProof.Instance.opened,
        Syntax.coreBody,Syntax.memAtom,Syntax.eqAtom,Syntax.unordered,Syntax.f,Syntax.x,Syntax.y,Syntax.p])
    8 (by decide)

def intersection : coreTheory.Proof (∀¹* intersectionBody) :=
  fromTemplate intersectionBody [⟨.m4,![&1,&0,&2,zero]⟩]
    (fun _ => member &2 (inter &1 &0) 🡘 (member &2 &1 ⋏ member &2 &0))
    [.atom 0,.natom 0] (by
      simp [PropositionalTemplate.Formula.meaning,FiniteInstanceProof.sequent,
        QuantifierProof.openBody,intersectionBody,member,inter,binary,zero,
        CoreInstance.toInstance,FiniteInstanceProof.Instance.opened,
        Syntax.coreBody,Syntax.memAtom,Syntax.f,Syntax.x,Syntax.y,Syntax.p])
    8 (by decide)

def complement : coreTheory.Proof (∀¹* complementBody) :=
  fromTemplate complementBody [⟨.m5,![&0,&1,zero,zero]⟩]
    (fun _ => member &1 (compl &0) 🡘 ∼member &1 &0)
    [.atom 0,.natom 0] (by
      simp [PropositionalTemplate.Formula.meaning,FiniteInstanceProof.sequent,
        QuantifierProof.openBody,complementBody,member,OperationSyntax.compl,binary,zero,
        CoreInstance.toInstance,FiniteInstanceProof.Instance.opened,
        Syntax.coreBody,Syntax.memAtom,Syntax.f,Syntax.z,Syntax.x,Syntax.y])
    8 (by decide)

def emptyAtoms : Nat → Proposition language
  | 0 => member &0 emptySet
  | 1 => member &0 singletonClass
  | _ => member &0 (compl singletonClass)

def emptyTemplate : List TemplateFormula :=
  [.natom 0,
    ((PropositionalTemplate.Formula.atom 0).iff (.and (.atom 1) (.atom 2))).neg,
    ((PropositionalTemplate.Formula.atom 2).iff (.natom 1)).neg]

def empty : coreTheory.Proof (∀¹* emptyBody) :=
  fromTemplate emptyBody
    [⟨.m4,![singletonClass,compl singletonClass,&0,zero]⟩,
      ⟨.m5,![singletonClass,&0,zero,zero]⟩]
    emptyAtoms emptyTemplate (by
      simp [emptyTemplate,emptyAtoms,PropositionalTemplate.Formula.meaning,
        PropositionalTemplate.Formula.neg,PropositionalTemplate.Formula.iff,
        PropositionalTemplate.Formula.implies,FiniteInstanceProof.sequent,
        QuantifierProof.openBody,emptyBody,member,emptySet,inter,OperationSyntax.compl,singletonClass,binary,zero,
        CoreInstance.toInstance,FiniteInstanceProof.Instance.opened,
        Syntax.coreBody,Syntax.memAtom,Syntax.f,Syntax.z,Syntax.x,Syntax.y,Syntax.p,
        Semiformula.imp_eq,LogicalConnective.iff]) 64 (by decide)

def universalAtoms : Nat → Proposition language
  | 0 => member &0 OperationSyntax.universal
  | 1 => member &0 emptySet
  | 2 => member &0 singletonClass
  | _ => member &0 (compl singletonClass)

def universalTemplate : List TemplateFormula :=
  [.atom 0,
    ((PropositionalTemplate.Formula.atom 0).iff (.natom 1)).neg,
    ((PropositionalTemplate.Formula.atom 1).iff (.and (.atom 2) (.atom 3))).neg,
    ((PropositionalTemplate.Formula.atom 3).iff (.natom 2)).neg]

def universal : coreTheory.Proof (∀¹* universalBody) :=
  fromTemplate universalBody
    [⟨.m5,![emptySet,&0,zero,zero]⟩,
      ⟨.m4,![singletonClass,compl singletonClass,&0,zero]⟩,
      ⟨.m5,![singletonClass,&0,zero,zero]⟩]
    universalAtoms universalTemplate (by
      simp [universalTemplate,universalAtoms,PropositionalTemplate.Formula.meaning,
        PropositionalTemplate.Formula.neg,PropositionalTemplate.Formula.iff,
        PropositionalTemplate.Formula.implies,FiniteInstanceProof.sequent,
        QuantifierProof.openBody,universalBody,member,OperationSyntax.universal,
        emptySet,inter,OperationSyntax.compl,singletonClass,binary,zero,
        CoreInstance.toInstance,FiniteInstanceProof.Instance.opened,
        Syntax.coreBody,Syntax.memAtom,Syntax.f,Syntax.z,Syntax.x,Syntax.y,Syntax.p,
        Semiformula.imp_eq,LogicalConnective.iff]) 96 (by decide)

def differenceAtoms : Nat → Proposition language
  | 0 => member &2 (OperationSyntax.difference &1 &0)
  | 1 => member &2 &1
  | 2 => member &2 &0
  | _ => member &2 (compl &0)

def differenceTemplate : List TemplateFormula :=
  [(PropositionalTemplate.Formula.atom 0).iff (.and (.atom 1) (.natom 2)),
    ((PropositionalTemplate.Formula.atom 0).iff (.and (.atom 1) (.atom 3))).neg,
    ((PropositionalTemplate.Formula.atom 3).iff (.natom 2)).neg]

def difference : coreTheory.Proof (∀¹* differenceBody) :=
  fromTemplate differenceBody
    [⟨.m4,![&1,compl &0,&2,zero]⟩,⟨.m5,![&0,&2,zero,zero]⟩]
    differenceAtoms differenceTemplate (by
      simp [differenceTemplate,differenceAtoms,PropositionalTemplate.Formula.meaning,
        PropositionalTemplate.Formula.neg,PropositionalTemplate.Formula.iff,
        PropositionalTemplate.Formula.implies,FiniteInstanceProof.sequent,
        QuantifierProof.openBody,differenceBody,member,OperationSyntax.difference,inter,OperationSyntax.compl,binary,zero,
        CoreInstance.toInstance,FiniteInstanceProof.Instance.opened,
        Syntax.coreBody,Syntax.memAtom,Syntax.f,Syntax.z,Syntax.x,Syntax.y,Syntax.p,
        Semiformula.imp_eq,LogicalConnective.iff]) 96 (by decide)

def unionAtoms : Nat → Proposition language
  | 0 => member &2 (OperationSyntax.union &1 &0)
  | 1 => member &2 &1
  | 2 => member &2 &0
  | 3 => member &2 (compl &1)
  | 4 => member &2 (compl &0)
  | _ => member &2 (inter (compl &1) (compl &0))

def unionTemplate : List TemplateFormula :=
  [(PropositionalTemplate.Formula.atom 0).iff (.or (.atom 1) (.atom 2)),
    ((PropositionalTemplate.Formula.atom 3).iff (.natom 1)).neg,
    ((PropositionalTemplate.Formula.atom 4).iff (.natom 2)).neg,
    ((PropositionalTemplate.Formula.atom 5).iff (.and (.atom 3) (.atom 4))).neg,
    ((PropositionalTemplate.Formula.atom 0).iff (.natom 5)).neg]

def union : coreTheory.Proof (∀¹* unionBody) :=
  fromTemplate unionBody
    [⟨.m5,![&1,&2,zero,zero]⟩,⟨.m5,![&0,&2,zero,zero]⟩,
      ⟨.m4,![compl &1,compl &0,&2,zero]⟩,
      ⟨.m5,![inter (compl &1) (compl &0),&2,zero,zero]⟩]
    unionAtoms unionTemplate (by
      simp [unionTemplate,unionAtoms,PropositionalTemplate.Formula.meaning,
        PropositionalTemplate.Formula.neg,PropositionalTemplate.Formula.iff,
        PropositionalTemplate.Formula.implies,FiniteInstanceProof.sequent,
        QuantifierProof.openBody,unionBody,member,OperationSyntax.union,inter,OperationSyntax.compl,binary,zero,
        CoreInstance.toInstance,FiniteInstanceProof.Instance.opened,
        Syntax.coreBody,Syntax.memAtom,Syntax.f,Syntax.z,Syntax.x,Syntax.y,Syntax.p,
        Semiformula.imp_eq,LogicalConnective.iff]) 160 (by decide)

end OpenTuring.Theory.NF.FiniteAxioms.BooleanDerivations
