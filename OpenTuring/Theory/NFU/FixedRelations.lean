module
public import OpenTuring.Theory.NFU.FixedSchemas
public import OpenTuring.SetTheory.Square.Context

/-! Extensional classes on the fixed domain whose binary predicates have
actual ambient homogeneous readers. Their relational algebra is assembled
from comprehension and the proved fixed-domain projection construction. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Cantorian
open OpenTuring.Logic.Membership
open OpenTuring.Calculus.RelationEquations
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

theorem fixedDefinable_product (cs : Axiom E)
    {r s : model.FixedPoint → model.FixedPoint → Prop}
    (first : model.FixedDefinable r) (second : model.FixedDefinable s) :
    model.FixedDefinable (fun x y => ∃z, r x z ∧ s z y) := by
  obtain ⟨R,rd,rr⟩ := first
  obtain ⟨T,td,tr⟩ := second
  have body : model.TupleTrace 3 (fun args => r (args 1) (args 0) ∧ s (args 0) (args 2)) := by
    apply model.tupleTrace_congr
      (model.tupleTrace_and (model.tupleTrace_binary (1 : Fin 3) 0 rd)
        (model.tupleTrace_binary (0 : Fin 3) 2 td))
    intro args
    exact and_congr (rr _ _).symm (tr _ _).symm
  obtain ⟨Q,defined,reading⟩ := model.tupleTrace_binary_reader
    (n := 0) (model.tupleTrace_ex cs body) Fin.elim0
  exact ⟨Q,defined,fun x y => (reading x y).symm⟩

namespace FixedRelation
variable {model}

def top : model.FixedRelation :=
  ⟨fun _ _ => True,⟨fun _ _ => True,Definable.falsity.not.congr
    (fun _ => ⟨fun _ => trivial,fun _ => False.elim⟩),fun _ _ => Iff.rfl⟩⟩

def identity : model.FixedRelation :=
  ⟨Eq,⟨Eq,Definable.eq 0 1 rfl,fun _ _ => ⟨congrArg Subtype.val,Subtype.ext⟩⟩⟩

def member : model.FixedRelation :=
  ⟨model.FixedMembership,model.GraphMembership,model.graphMembership_defined 0 1 rfl,
    fun _ _ => Iff.rfl⟩

def subset (cs : Axiom E) : model.FixedRelation :=
  ⟨Subset model.FixedMembership,model.fixed_pure_defined cs
    (PureBinary.of_formula (.all (.imp (.mem 0 1) (.mem 0 2)))
      ⟨⟨by decide,by decide⟩,⟨by decide,by decide⟩⟩ (fun _ => Iff.rfl))⟩

def complement (r : model.FixedRelation) : model.FixedRelation :=
  ⟨fun x y => ¬r.holds x y,by
    obtain ⟨R,defined,reading⟩ := r.defined
    exact ⟨fun x y => ¬R x y,defined.not,fun x y => not_congr (reading x y)⟩⟩

def converse (r : model.FixedRelation) : model.FixedRelation :=
  ⟨fun x y => r.holds y x,by
    obtain ⟨R,defined,reading⟩ := r.defined
    exact ⟨fun x y => R y x,defined.binaryRelation 1 0 rfl,fun x y => reading y x⟩⟩

def nand (r s : model.FixedRelation) : model.FixedRelation :=
  ⟨fun x y => ¬(r.holds x y ∧ s.holds x y),by
    obtain ⟨R,rd,rr⟩ := r.defined
    obtain ⟨T,td,tr⟩ := s.defined
    exact ⟨fun x y => ¬(R x y ∧ T x y),(rd.and td).not,
      fun x y => not_congr (and_congr (rr x y) (tr x y))⟩⟩

def product (cs : Axiom E) (r s : model.FixedRelation) : model.FixedRelation :=
  ⟨fun x y => ∃z, r.holds x z ∧ s.holds z y,model.fixedDefinable_product cs r.defined s.defined⟩

def algebra (cs : Axiom E) : Algebra model.FixedRelation where
  constant
    | .I => identity
    | .E => member
    | .T => subset cs
    | _ => top
  neg := complement
  converse := converse
  nand := nand
  product := product cs
  choice := id
  localRel := id
  node x _ _ := x

def square (cs : Axiom E) : SquareRepresentation (algebra (model := model) cs) model.FixedPoint where
  rel := FixedRelation.holds
  complement _ _ _ := Iff.rfl
  converse _ _ _ := Iff.rfl
  nand _ _ _ _ := Iff.rfl
  product _ _ _ _ := Iff.rfl
  universal _ _ := Iff.rfl
  identity _ _ := Iff.rfl

end FixedRelation
end OpenTuring.Theory.NFU.SetModel
