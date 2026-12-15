module
public import OpenTuring.Theory.NF.Graphs

/-! A fixed finite presentation of pure NF in the membership language.

The eleven comprehension instances below provide exactly the elementary
operations used by `FiniteBasis`. Together with extensionality and the four
logical equality axioms they form a list of sixteen closed NF axioms. The
construction does not add operation symbols or a Cantorian axiom.
-/
@[expose] public section
namespace OpenTuring.Theory.NF.FinitePresentation
open OpenTuring.Logic.Membership
open OpenTuring.SetTheory.Axioms

inductive Comprehension where
  | unordered | intersection | complement | liftPair | liftSecond | liftFirst
  | rightCylinder | allSlice | converse | singletonClass | subsetRelation
  deriving DecidableEq, Repr

namespace Comprehension

def parameters : Comprehension → Nat
  | .unordered | .intersection => 2
  | .singletonClass | .subsetRelation => 0
  | _ => 1

/-- Slot zero is the element being comprehended; the remaining slots are
the displayed parameters. All pair assertions use the ordinary membership
definitions of unordered and Kuratowski pairs. -/
def body : (c : Comprehension) → ScopedFormula (c.parameters + 1)
  | .unordered => .either (.eqAt 0 1) (.eqAt 0 2)
  | .intersection => .both (.memAt 0 1) (.memAt 0 2)
  | .complement => .neg (.memAt 0 1)
  | .liftPair => .ex (.ex (.ex (.ex (.ex
      (.both (.pair 4 4 2) (.both (.pair 3 3 1)
        (.both (.orderedPair 2 1 5) (.both (.orderedPair 4 3 0) (.memAt 0 6)))))))))
  | .liftSecond => .ex (.ex (.ex (.ex (.ex (.ex (.ex
      (.both (.pair 6 6 3) (.both (.pair 3 3 2)
        (.both (.orderedPair 5 4 1) (.both (.orderedPair 2 1 7)
          (.both (.orderedPair 6 4 0) (.memAt 0 8))))))))))))
  | .liftFirst => .ex (.ex (.ex (.ex (.ex (.ex (.ex
      (.both (.pair 6 6 3) (.both (.pair 3 3 2)
        (.both (.orderedPair 5 4 1) (.both (.orderedPair 2 1 7)
          (.both (.orderedPair 6 5 0) (.memAt 0 8))))))))))))
  | .rightCylinder => .ex (.ex (.both (.orderedPair 1 0 2) (.memAt 0 3)))
  | .allSlice => .all (.ex (.ex (.both (.pair 3 3 1)
      (.both (.orderedPair 2 1 0) (.memAt 0 4)))))
  | .converse => .ex (.ex (.ex (.both (.orderedPair 2 1 3)
      (.both (.orderedPair 1 2 0) (.memAt 0 4)))))
  | .singletonClass => .ex (.pair 0 0 1)
  | .subsetRelation => .ex (.ex (.both (.orderedPair 1 0 2)
      (.all (.implies (.memAt 0 2) (.memAt 0 1)))))

theorem stratified (c : Comprehension) : Stratified c.body.formula := by
  cases c with
  | unordered => exact ⟨fun _ => 0, rfl, rfl⟩
  | intersection => exact ⟨fun i => if i = 0 then 0 else 1, rfl, rfl⟩
  | complement => exact ⟨fun i => if i = 0 then 0 else 1, rfl, trivial⟩
  | liftPair =>
    refine ⟨fun _ => 3, 0, 0, 1, 1, 2, ?_, ?_, ?_, ?_, rfl⟩
    · apply stratifiedAt_pair <;> rfl
    · apply stratifiedAt_pair <;> rfl
    · apply stratifiedAt_orderedPair <;> rfl
    · apply stratifiedAt_orderedPair <;> rfl
  | liftSecond =>
    refine ⟨fun i => if i = 0 then 4 else 3, 0, 0, 0, 1, 2, 2, 2,
      ?_, ?_, ?_, ?_, ?_, rfl⟩
    · apply stratifiedAt_pair <;> rfl
    · apply stratifiedAt_pair <;> rfl
    · apply stratifiedAt_orderedPair <;> rfl
    · apply stratifiedAt_orderedPair <;> rfl
    · apply stratifiedAt_orderedPair <;> rfl
  | liftFirst =>
    refine ⟨fun i => if i = 0 then 4 else 3, 0, 0, 0, 1, 2, 2, 2,
      ?_, ?_, ?_, ?_, ?_, rfl⟩
    · apply stratifiedAt_pair <;> rfl
    · apply stratifiedAt_pair <;> rfl
    · apply stratifiedAt_orderedPair <;> rfl
    · apply stratifiedAt_orderedPair <;> rfl
    · apply stratifiedAt_orderedPair <;> rfl
  | rightCylinder =>
    refine ⟨fun i => if i = 0 then 2 else 1, 0, 0, ?_, rfl⟩
    apply stratifiedAt_orderedPair <;> rfl
  | allSlice =>
    refine ⟨fun i => if i = 0 then 0 else 4, 1, 1, 3, ?_, ?_, rfl⟩
    · apply stratifiedAt_pair <;> rfl
    · apply stratifiedAt_orderedPair <;> rfl
  | converse =>
    refine ⟨fun i => if i = 0 then 2 else 3, 0, 0, 2, ?_, ?_, rfl⟩
    · apply stratifiedAt_orderedPair <;> rfl
    · apply stratifiedAt_orderedPair <;> rfl
  | singletonClass =>
    refine ⟨fun _ => 1, 0, ?_⟩
    apply stratifiedAt_pair <;> rfl
  | subsetRelation =>
    refine ⟨fun _ => 3, 1, 1, ?_, 0, rfl, rfl⟩
    apply stratifiedAt_orderedPair <;> rfl

def sentence (c : Comprehension) : Formula :=
  comprehensionSchema c.parameters c.body.formula

theorem closed (c : Comprehension) : Closed c.sentence :=
  comprehension_closed c.body.bound

theorem nfAxiom (c : Comprehension) : NF.Axiom c.sentence :=
  .inr (.inr ⟨c.parameters, c.body.formula, c.body.bound, c.stratified, rfl⟩)

def all : List Comprehension :=
  [.unordered,.intersection,.complement,.liftPair,.liftSecond,.liftFirst,
    .rightCylinder,.allSlice,.converse,.singletonClass,.subsetRelation]

theorem mem_all (c : Comprehension) : c ∈ all := by cases c <;> simp [all]

end Comprehension

def axioms : List Formula :=
  [fixedRefl, fixedSym, fixedTrans, fixedEqElem, fixedExt] ++
    Comprehension.all.map Comprehension.sentence

def Axiom : Theory := fun p => p ∈ axioms

theorem axiom_iff {p : Formula} : Axiom p ↔
    NF.LogicalEqualityAxiom p ∨ p = fixedExt ∨ ∃ c : Comprehension, p = c.sentence := by
  simp only [Axiom,axioms,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_map,NF.LogicalEqualityAxiom]
  constructor
  · rintro (h | ⟨c,_,rfl⟩)
    · rcases h with h | h | h | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr (.inl h))
      · exact .inl (.inr (.inr (.inl h)))
      · exact .inl (.inr (.inr (.inr h)))
      · exact .inr (.inl h)
    · exact .inr (.inr ⟨c,rfl⟩)
  · rintro (h | h | ⟨c,rfl⟩)
    · rcases h with h | h | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr (.inl h))
      · exact .inl (.inr (.inr (.inl h)))
      · exact .inl (.inr (.inr (.inr (.inl h))))
    · exact .inl (.inr (.inr (.inr (.inr h))))
    · exact .inr ⟨c,c.mem_all,rfl⟩

theorem sub_nf {p : Formula} (h : Axiom p) : NF.Axiom p := by
  rcases axiom_iff.mp h with h | rfl | ⟨c,rfl⟩
  · exact .inl h
  · exact .inr (.inl rfl)
  · exact c.nfAxiom

theorem closed {p : Formula} (h : Axiom p) : Closed p := NF.axiom_closed (sub_nf h)

theorem comprehension_mem (c : Comprehension) : Axiom c.sentence :=
  axiom_iff.mpr (.inr (.inr ⟨c,rfl⟩))

theorem equalityDerivations : Theory.EqualityDerivations Axiom :=
  .of_axioms (axiom_iff.mpr (.inl (.inl rfl)))
    (axiom_iff.mpr (.inl (.inr (.inl rfl))))
    (axiom_iff.mpr (.inl (.inr (.inr (.inl rfl)))))
    (axiom_iff.mpr (.inl (.inr (.inr (.inr rfl)))))

theorem length_axioms : axioms.length = 16 := rfl

end OpenTuring.Theory.NF.FinitePresentation
