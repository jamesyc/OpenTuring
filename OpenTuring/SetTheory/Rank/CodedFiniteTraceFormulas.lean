module
public import Foundation.FirstOrder.SetTheory.Ordinal
public import OpenTuring.SetTheory.Coding.AssignmentCode
public import OpenTuring.FirstOrder.MembershipFragment
public import OpenTuring.Store
public import OpenTuring.SetTheory.Rank.CodedFiniteTraces
public import Init.Core
public import Init.Prelude
public import OpenTuring.SetTheory.Rank.FoundationSemantics

@[expose] public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.RankStatement.Trace
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)
local notation "Point" => Domain E

variable {D U C : V}

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem independent_relation (R : V → V → Prop) {i x y : Point D} (hx : x ≠ i) (hy : y ≠ i) :
    Independent i (fun f => R (f x).val (f y).val) := by
  intro f k same
  change R (f x).val (f y).val ↔ R (k x).val (k y).val
  rw [same x hx, same y hy]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem independent_imp {i : Point D} {P Q : Map D → Prop}
    (p : Independent i P) (q : Independent i Q) : Independent i (fun f => P f → Q f) :=
  fun f k same => imp_congr (p f k same) (q f k same)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem independent_iff {i : Point D} {P Q : Map D → Prop}
    (p : Independent i P) (q : Independent i Q) : Independent i (fun f => P f ↔ Q f) :=
  fun f k same => ⟨fun h => (p f k same).symm.trans (h.trans (q f k same)),
    fun h => (p f k same).trans (h.trans (q f k same).symm)⟩

theorem empty (family : TruthSets E D U C)
    (x i spare : Point D) (xi : x ≠ i) (ispare : i ≠ spare) (xs : x ≠ spare) :
    Trace C (fun f => ∀ w : Point D, w.val ∉ (f x).val) := by
  classical
  have memIndependent := independent_relation E ispare xs
  have notMem := neg (C := C) family spare (atom family i x) memIndependent
  have invariant : Independent spare (fun f => (f i).val ∉ (f x).val) :=
    fun f k same => not_congr (memIndependent f k same)
  apply (all_at (C := C) family i spare notMem invariant).congr
  intro f
  constructor
  · intro quantified w
    let k := OpenTuring.Store.set f i w
    have same : SameAway i f k := fun j hj => by simp [k, hj]
    simpa [k, OpenTuring.Store.set, xi] using quantified k same
  · intro emptyAt k same
    rw [← same x xi]
    exact emptyAt (k i)

theorem subset (family : TruthSets E D U C) (transitive : IsTransitive D)
    (x y i spare : Point D) (xi : x ≠ i) (yi : y ≠ i) (ispare : i ≠ spare)
    (xs : x ≠ spare) (ys : y ≠ spare) : Trace C (fun f => (f x).val ⊆ (f y).val) := by
  classical
  have leftIndependent := independent_relation E ispare xs
  have rightIndependent := independent_relation E ispare ys
  have implication := imply (C := C) family spare (atom family i x) (atom family i y) leftIndependent rightIndependent
  apply (all_at (C := C) family i spare implication (independent_imp leftIndependent rightIndependent)).congr
  intro f
  constructor
  · intro quantified z hz
    let z' : Point D := ⟨z, transitive.transitive _ (f x).property z hz⟩
    let k := OpenTuring.Store.set f i z'
    have same : SameAway i f k := fun j hj => by simp [k, hj]
    have test := quantified k same
    have inside : (k i).val ∈ (k x).val := by
      simpa [k, z', OpenTuring.Store.set, xi] using hz
    simpa [k, z', OpenTuring.Store.set, yi] using test inside
  · intro included k same belongs
    rw [← same x xi] at belongs
    rw [← same y yi]
    exact included _ belongs

/-- The power formula measures subsets and membership within the same
transitive domain. Its inner quantifier uses an available label from the
outer equality test. -/
theorem relative_power (family : TruthSets E D U C) (transitive : IsTransitive D)
    (x y i spare : Point D) (xy : x ≠ y) (xi : x ≠ i) (yi : y ≠ i)
    (ispare : i ≠ spare) (xs : x ≠ spare) (ys : y ≠ spare) :
    Trace C (fun f => ∀ w : Point D, w.val ∈ (f y).val ↔ w.val ⊆ (f x).val) := by
  classical
  have memIndependent := independent_relation E ispare ys
  have subIndependent := independent_relation (fun a b : V => a ⊆ b) ispare xs
  have powerCondition := iff_at (C := C) family spare (atom family i y)
    (subset family transitive i x spare y ispare xs ys.symm yi.symm xy) memIndependent subIndependent
  apply (all_at (C := C) family i spare powerCondition (independent_iff memIndependent subIndependent)).congr
  intro f
  constructor
  · intro quantified w
    let k := OpenTuring.Store.set f i w
    have same : SameAway i f k := fun j hj => by simp [k, hj]
    simpa [k, OpenTuring.Store.set, xi, yi] using quantified k same
  · intro powerSet k same
    rw [← same x xi, ← same y yi]
    exact powerSet (k i)

end OpenTuring.SetTheory.RankStatement.Trace
