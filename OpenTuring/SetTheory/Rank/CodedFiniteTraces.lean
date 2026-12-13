module
public import Foundation.FirstOrder.SetTheory.Z.Z
public import OpenTuring.SetTheory.Coding.AssignmentCode
public import OpenTuring.FirstOrder.MembershipFragment
public import OpenTuring.Store
public import OpenTuring.SetTheory.Coding.SetAssignments
public import OpenTuring.SetTheory.Coding.TruthOperations
public import OpenTuring.SetTheory.Coding.FoundationOperations
public import OpenTuring.SetTheory.Rank.CodedWitness
public import Init.Core
public import Init.Prelude
public import OpenTuring.SetTheory.Rank.FoundationSemantics

@[expose] public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.RankStatement
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode OpenTuring.SetTheory.Coding.SetAssignments

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)
local notation "Point" => Domain E

abbrev Map (D : V) := Point D → Point D

def SameAway {D : V} (i : Point D) (f k : Map D) : Prop := ∀ x, x ≠ i → f x = k x

def Independent {D : V} (i : Point D) (P : Map D → Prop) : Prop :=
  ∀ f k, SameAway i f k → (P f ↔ P k)

/-- An archive truth set represents a predicate on the decoded assignments. -/
def Trace {D : V} (C : V) (P : Map D → Prop) : Prop :=
  ∃ R ∈ C, ∀ g f, Encodes E D g f → (g ∈ R ↔ P f)

namespace Trace

variable {D U C : V}
variable {P Q : Map D → Prop}

private theorem encodes_mem (family : TruthSets E D U C) {g : V} {f : Map D} (code : Encodes E D g f) : g ∈ U :=
  (family.codes g).mpr ((is_map_iff_encodes (OpenTuring.SetTheory.Coding.FoundationOperations.setOperations (V := V))).mpr ⟨f, code⟩)

theorem atom (family : TruthSets E D U C) (x y : Point D) : Trace C (fun f => (f x).val ∈ (f y).val) := by
  obtain ⟨R, hR, spec⟩ := family.atom x y
  refine ⟨R, hR, fun g f code => (spec g (encodes_mem family code)).trans ?_⟩
  constructor
  · intro holds
    exact holds _ _ ((code.at_iff x _).mpr rfl) ((code.at_iff y _).mpr rfl)
  · intro holds a b ha hb
    rw [← (code.at_iff x a).mp ha, ← (code.at_iff y b).mp hb]
    exact holds

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem congr (h : Trace C P) (same : ∀ f, P f ↔ Q f) : Trace C Q := by
  obtain ⟨R, hR, spec⟩ := h
  exact ⟨R, hR, fun g f code => (spec g f code).trans (same f)⟩

theorem falsum (family : TruthSets E D U C) (i : Point D) : Trace C (fun _ : Map D => False) :=
  (atom family i i).congr (fun f => ⟨mem_irrefl (f i).val, False.elim⟩)

theorem imply (family : TruthSets E D U C) (i : Point D) (a : Trace C P) (b : Trace C Q)
    (left : Independent i P) (right : Independent i Q) : Trace C (fun f => P f → Q f) := by
  obtain ⟨A, hA, specA⟩ := a
  obtain ⟨B, hB, specB⟩ := b
  obtain ⟨R, hR, spec⟩ := family.close i A B hA hB
  refine ⟨R, hR, fun g f code => (spec g (encodes_mem family code)).trans ⟨?_, ?_⟩⟩
  · rintro ⟨u, hu, imp, agree⟩ premise
    obtain ⟨k, codeK⟩ := (is_map_iff_encodes (OpenTuring.SetTheory.Coding.FoundationOperations.setOperations (V := V))).mp ((family.codes u).mp hu)
    have same : SameAway i f k := fun x hx => (agree.preserves (OpenTuring.SetTheory.Coding.FoundationOperations.setOperations (V := V)) code codeK hx).symm
    exact (right f k same).mpr ((specB u k codeK).mp (imp ((specA u k codeK).mpr ((left f k same).mp premise))))
  · intro implication
    exact ⟨g, encodes_mem family code, fun ha => (specB g f code).mpr (implication ((specA g f code).mp ha)),
      fun p hp absent => (absent hp).elim⟩

theorem neg (family : TruthSets E D U C) (i : Point D) (a : Trace C P) (independent : Independent i P) : Trace C (fun f => ¬ P f) :=
  imply family i a (falsum family i) independent (fun _ _ _ => Iff.rfl)

theorem verum (family : TruthSets E D U C) (i : Point D) : Trace C (fun _ : Map D => True) :=
  (neg family i (falsum family i) (fun _ _ _ => Iff.rfl)).congr (fun _ => by simp)

theorem exists_at (family : TruthSets E D U C) (i : Point D) (a : Trace C P) : Trace C (fun f => ∃ k, SameAway i f k ∧ P k) := by
  classical
  obtain ⟨T, hT, full⟩ := verum family i
  obtain ⟨A, hA, specA⟩ := a
  obtain ⟨R, hR, spec⟩ := family.close i T A hT hA
  let ops := OpenTuring.SetTheory.Coding.FoundationOperations.setOperations (V := V)
  refine ⟨R, hR, fun g f code => (spec g (encodes_mem family code)).trans ⟨?_, ?_⟩⟩
  · rintro ⟨u, hu, imp, agree⟩
    obtain ⟨k, codeK⟩ := (is_map_iff_encodes ops).mp ((family.codes u).mp hu)
    exact ⟨k, fun x hx => (agree.preserves ops code codeK hx).symm,
      (specA u k codeK).mp (imp ((full u k codeK).mpr trivial))⟩
  · rintro ⟨k, same, holds⟩
    obtain ⟨u, codeK, agree⟩ := code.replace ops i (k i)
    have update : OpenTuring.Store.set f i (k i) = k := by
      funext x
      by_cases atI : x = i
      · simp [OpenTuring.Store.set, atI]
      · simp [OpenTuring.Store.set, atI, same x atI]
    rw [update] at codeK
    exact ⟨u, encodes_mem family codeK, fun _ => (specA u k codeK).mpr holds, agree⟩

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem dependency_after_quantifier (i spare : Point D)
    (independent : Independent spare P) :
    Independent spare (fun f => ∃ k, SameAway i f k ∧ P k) := by
  classical
  intro f g fg
  have forward (h k : Map D) (same : SameAway spare h k) :
      (∃ p, SameAway i h p ∧ P p) → ∃ q, SameAway i k q ∧ P q := by
    rintro ⟨p, hp, holds⟩
    by_cases sameLabel : i = spare
    · subst spare
      exact ⟨p, fun x hx => (same x hx).symm.trans (hp x hx), holds⟩
    · let q := OpenTuring.Store.set k i (p i)
      refine ⟨q, fun x hx => by simp [q, hx], ?_⟩
      apply (independent p q ?_).mp holds
      intro x hx
      by_cases xi : x = i
      · subst x
        simp [q]
      · simpa [q, OpenTuring.Store.set, xi] using (hp x xi).symm.trans (same x hx)
  exact ⟨forward f g fg, forward g f (fun x hx => (fg x hx).symm)⟩

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem independent_not (i : Point D) (h : Independent i P) : Independent i (fun f => ¬ P f) :=
  fun f k same => not_congr (h f k same)

theorem all_at (family : TruthSets E D U C) (i spare : Point D) (a : Trace C P) (unused : Independent spare P) :
    Trace C (fun f => ∀ k, SameAway i f k → P k) := by
  classical
  have notA := neg family spare a unused
  have witness := exists_at family i notA
  exact (neg family spare witness (dependency_after_quantifier i spare (independent_not spare unused))).congr
    (fun f => by simp)

theorem iff_at (family : TruthSets E D U C) (i : Point D) (a : Trace C P) (b : Trace C Q)
    (left : Independent i P) (right : Independent i Q) : Trace C (fun f => P f ↔ Q f) := by
  classical
  have conditional (f k : Map D) (same : SameAway i f k) : (P f → Q f) ↔ (P k → Q k) :=
    imp_congr (left f k same) (right f k same)
  have reverse (f k : Map D) (same : SameAway i f k) : (Q f → P f) ↔ (Q k → P k) :=
    imp_congr (right f k same) (left f k same)
  have aToB := imply family i a b left right
  have bToA := imply family i b a right left
  have fail := imply family i aToB (neg family i bToA reverse) conditional (independent_not i reverse)
  have failIndependent : Independent i (fun f => (P f → Q f) → ¬ (Q f → P f)) :=
    fun f k same => imp_congr (conditional f k same) (not_congr (reverse f k same))
  exact (neg family i fail failIndependent).congr (fun f => by simp [iff_iff_implies_and_implies])

theorem transfer {j : V} {f : Map D} (compare : IdentityTransfer D j C) (a : Trace C P)
    (code : Encodes E D j f) (valid : P id) : P f := by
  obtain ⟨R, hR, spec⟩ := a
  let identityGraph := OpenTuring.SetTheory.Coding.SetAssignments.identity D
  have diagonal (x : V) (hx : x ∈ D) : At E identityGraph x x := (diagonal_at D x x).mpr ⟨hx, rfl⟩
  have idCode : Encodes E D identityGraph id := by
    refine ⟨((mem_universe D _).mp (identity_mem_universe D)).1, fun x y => ?_⟩
    exact (diagonal_at D x.val y).trans ⟨fun h => h.2.symm, fun same => ⟨x.property, same.symm⟩⟩
  exact (spec j f code).mp (compare R hR ⟨identityGraph, (spec _ id idCode).mpr valid, diagonal⟩)

end Trace

end OpenTuring.SetTheory.RankStatement
