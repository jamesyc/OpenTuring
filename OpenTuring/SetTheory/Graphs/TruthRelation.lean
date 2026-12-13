module
public import OpenTuring.SetTheory.Graphs.TaggedRelation
public import Foundation.FirstOrder.SetTheory.TransitiveClosure
public import Mathlib.Tactic.FinCases

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.SetTheory.Graph

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.FirstOrder

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "memRel" => (fun x y : V => x ∈ y)

/-- The finite relational expansion records zero, successor, pairing, the
distinguished domain, syntax rows, typed assignments, and both truth values.
Syntax indices and the truth table may be internally nonstandard. -/
def truthRelations (w D : V) (tag : Fin 8) (p : V) : Prop :=
  let a := tupleEntry (n := 6) 0 p
  let c := tupleEntry (n := 6) 1 p
  let r := tupleEntry (n := 6) 2 p
  let M := tupleEntry (n := 6) 3 p
  let i := tupleEntry (n := 6) 4 p
  let f := tupleEntry (n := 6) 5 p
  match tag.val with
  | 0 => a = 0
  | 1 => c = succ a
  | 2 => r = ⟨a,c⟩ₖ
  | 3 => a = D
  | 4 => Internal.SyntaxCode memRel w a c r
  | 5 => Internal.FunctionInto memRel f a M
  | 6 => RowSatisfies a c r M i f
  | _ => ¬ RowSatisfies a c r M i f

def truthPredicate (w D : V) : V → Prop := TaggedRelation (n := 6) (truthRelations w D)

open UncheckedSetFormula in
private theorem builder_on_tuple_definable (w : V) (p : UncheckedSetFormula) :
    ℒₛₑₜ-predicate (fun object =>
      holds memRel p 7 (fun i => if hi : i < 6 then tupleEntry ⟨i,hi⟩ object else w) w) := by
  let s : Nat → V := fun _ => w
  let Q (b : Fin 7 → V) :=
    eval memRel (p 7) (OpenTuring.Logic.Membership.Foundation.certificateAssignment 7 b s)
  have qDef : FFL.FirstOrder.Language.Definable ℒₛₑₜ Q :=
    ⟨Representation.NDSemantics.parameterFormula 7 (p 7) s,
      Representation.NDSemantics.parameter_eval 7 (p 7) s⟩
  let slot (i : Fin 7) (object : V) :=
    if hi : 6 - i.val < 6 then tupleEntry ⟨6 - i.val,hi⟩ object else w
  have slotDef (i : Fin 7) : ℒₛₑₜ-function₁ (slot i) := by
    by_cases hi : 6 - i.val < 6
    · simpa only [slot, dite_eq_left hi] using tupleEntry_definable (V := V) ⟨6 - i.val,hi⟩
    · simp only [slot, dite_eq_right hi]
      exact FFL.FirstOrder.Language.DefinableFunction.const _
  have sub := qDef.substitution (f := fun i v => slot i (v 0)) slotDef
  apply sub.of_iff
  intro v
  have read :
      OpenTuring.Logic.Membership.Foundation.certificateAssignment 7 (fun i => slot i (v 0)) s =
      assignment 7 (fun i => if hi : i < 6 then tupleEntry ⟨i,hi⟩ (v 0) else w) w := by
    funext i
    by_cases hi : i < 7
    · simp only [OpenTuring.Logic.Membership.Foundation.certificateAssignment,
        assignment, hi, ite_true, dite_true, slot]
      rw [show 7 - (i + 1) = 6 - i by omega]
    · simp [OpenTuring.Logic.Membership.Foundation.certificateAssignment, assignment, hi, s]
  change eval memRel (p 7) _ ↔ Q _
  rw [← read]

set_option maxHeartbeats 3000000 in
private theorem truthRelations_definable (w D : V) (tag : Fin 8) :
    ℒₛₑₜ-predicate (truthRelations w D tag) := by
  have hi (i : Fin 6) := tupleEntry_definable (V := V) i
  fin_cases tag
  · change ℒₛₑₜ-predicate (fun p => tupleEntry (0 : Fin 6) p = 0)
    definability
  · change ℒₛₑₜ-predicate (fun p => tupleEntry (1 : Fin 6) p = succ (tupleEntry (0 : Fin 6) p))
    definability
  · change ℒₛₑₜ-predicate (fun p => tupleEntry (2 : Fin 6) p = ⟨tupleEntry (0 : Fin 6) p,tupleEntry (1 : Fin 6) p⟩ₖ)
    definability
  · change ℒₛₑₜ-predicate (fun p => tupleEntry (0 : Fin 6) p = D)
    definability
  · apply (builder_on_tuple_definable w (UncheckedSetFormula.syntaxCode 6 0 1 2)).of_iff
    intro v
    let env (i : Nat) := if hi : i < 6 then tupleEntry ⟨i,hi⟩ v else w
    simpa [truthRelations,env] using
      (UncheckedSetFormula.holds_syntaxCode (E := memRel) (env := env) (default := w)
        (d := 7) (w := 6) (a := 0) (c := 1) (r := 2)
        (by decide) (by decide) (by decide) (by decide)).symm
  · apply (builder_on_tuple_definable w (UncheckedSetFormula.functionInto 5 0 3)).of_iff
    intro v
    let env (i : Nat) := if hi : i < 6 then tupleEntry ⟨i,hi⟩ v else w
    simpa [truthRelations,env] using
      (UncheckedSetFormula.holds_functionInto (E := memRel) (env := env) (default := w)
        (d := 7) (f := 5) (a := 0) (b := 3) (by decide) (by decide) (by decide)).symm
  · let p := UncheckedSetFormula.someSet fun sat => UncheckedSetFormula.both
      (UncheckedSetFormula.truthSet 0 1 2 3 sat) (UncheckedSetFormula.graphValue sat 4 5)
    apply (builder_on_tuple_definable w p).of_iff
    intro v
    change RowSatisfies _ _ _ _ _ _ ↔ UncheckedSetFormula.holds memRel p 7 _ w
    simp (disch := omega) only [p, UncheckedSetFormula.holds_someSet, UncheckedSetFormula.holds_both,
      UncheckedSetFormula.holds_truthSet, UncheckedSetFormula.holds_graphValue, OpenTuring.Store.get_set,
      OpenTuring.Store.get_set_other, RowSatisfies]
    rfl
  · let p := UncheckedSetFormula.someSet fun sat => UncheckedSetFormula.both
      (UncheckedSetFormula.truthSet 0 1 2 3 sat) (UncheckedSetFormula.graphValue sat 4 5)
    apply (builder_on_tuple_definable w (UncheckedSetFormula.neg p)).of_iff
    intro v
    change ¬ RowSatisfies _ _ _ _ _ _ ↔ UncheckedSetFormula.holds memRel (UncheckedSetFormula.neg p) 7 _ w
    simp (disch := omega) only [p, UncheckedSetFormula.holds_neg, UncheckedSetFormula.holds_someSet, UncheckedSetFormula.holds_both,
      UncheckedSetFormula.holds_truthSet, UncheckedSetFormula.holds_graphValue, OpenTuring.Store.get_set,
      OpenTuring.Store.get_set_other, RowSatisfies]
    rfl

theorem truthPredicate_definable (w D : V) : ℒₛₑₜ-predicate (truthPredicate w D) :=
  taggedRelation_definable _ (truthRelations_definable w D)

noncomputable def syntaxBound (w : V) : V := w ×ˢ (w ×ˢ (w ×ˢ w))

theorem syntax_subset {w a c r : V} (omega : OpenTuring.SetTheory.Arithmetic.Omega memRel w)
    (code : Internal.SyntaxCode memRel w a c r) : r ⊆ syntaxBound w := by
  intro p hp
  obtain ⟨i,row,inside,pair⟩ := code.2.2.2.1.2 p hp
  obtain ⟨tag,x,y,⟨value,ops,read,tagPair,argsPair⟩,hx,hy,valid⟩ :=
    code.2.2.2.2 i inside
  have ht : tag ∈ w := by
    rcases valid with ⟨kind,_⟩ | ⟨kind,_⟩ | ⟨kind,_⟩ | ⟨kind,_⟩ | ⟨kind,_⟩
    all_goals
      exact ((zfContext (V := V)).numeral_def _ _ |>.mp kind).symm ▸
        (zfContext (V := V)).numeral_in_omega omega _
  obtain ⟨_,_,one⟩ := code.2.2.2.1.1 i inside
  have rowEq : row = value := (one row ⟨p,hp,pair⟩).trans (one value read).symm
  have iNat := ((zfContext (V := V)).omega_ordinal omega).transitive c code.2.1 i inside
  have rEq := (Arithmetic.orderedPair_iff i row p).mp pair
  rw [rEq,rowEq,(Arithmetic.orderedPair_iff tag ops value).mp tagPair,
    (Arithmetic.orderedPair_iff x y ops).mp argsPair]
  exact kpair_mem_iff.mpr ⟨iNat,kpair_mem_iff.mpr ⟨ht,kpair_mem_iff.mpr ⟨hx,hy⟩⟩⟩

theorem assignment_subset {w a M D f : V} (omega : OpenTuring.SetTheory.Arithmetic.Omega memRel w) (aNat : a ∈ w)
    (sub : M ⊆ D) (typed : Internal.FunctionInto memRel f a M) : f ⊆ w ×ˢ D := by
  intro p hp
  obtain ⟨i,x,hi,pair⟩ := typed.1.2 p hp
  have xi := typed.2 i hi x ⟨p,hp,pair⟩
  rw [(Arithmetic.orderedPair_iff i x p).mp pair]
  exact kpair_mem_iff.mpr ⟨((zfContext (V := V)).omega_ordinal omega).transitive a aNat i hi,sub x xi⟩

end OpenTuring.SetTheory.Graph
