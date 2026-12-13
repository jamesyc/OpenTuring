module
public import OpenTuring.Calculus.SevenHead.Gate.Assignments
public import OpenTuring.Calculus.SevenHead.Gate.Code
public import OpenTuring.SetTheory.Hulls.ScottHull
public import OpenTuring.SetTheory.GateModel.Hull

@[expose] public section

namespace OpenTuring.SetTheory.Representation.FoundationBridge
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Calculus.SevenHead.Codes

theorem named_eval_definable {V : Type*} [SetStructure V]
 (A : OpenTuring.Calculus.SevenHead.Codes.Formula) {k : Nat} (s : Nat → (Fin k → V) → V)
 (hs : ∀ i, Language.DefinableFunction (L := Language.set) (s i)) :
 Language.Definable (L := Language.set) (fun v => A.eval (fun x y : V => x ∈ y) (fun i => s i v)) := by
 induction A generalizing k with
 | truth => exact Language.Definable.const True
 | mem i j => exact Language.DefinableRel.comp (P := Membership.mem) (hs j) (hs i)
 | eq i j => exact Language.DefinableRel.comp (P := Eq) (hs i) (hs j)
 | imp A B ia ib => exact (ia s hs).imp (ib s hs)
 | all i A ih =>
   apply Language.Definable.all
   apply ih
   intro j
   by_cases he : j=i
   · subst j
     simpa only [OpenTuring.Store.set,ite_eq_left] using
       (Language.DefinableFunction.projection (L := ℒₛₑₜ) (M := V) (k := k+1) 0)
   · change Language.DefinableFunction (L := Language.set) (fun v : Fin (k+1) → V => OpenTuring.Store.set (fun j => s j (fun l => v l.succ)) i (v 0) j)
     simp only [OpenTuring.Store.set,he]
     exact Language.DefinableFunction.substitution (hs j)
       (fun l => Language.DefinableFunction.projection l.succ)

theorem decoded_relation_definable {V : Type*} [SetStructure V]
 (a d h : Nat) (s : Nat → V) :
 ℒₛₑₜ-relation (fun u v => evalCode (fun x y : V => x ∈ y) a (OpenTuring.Store.set (OpenTuring.Store.set s d u) h v)) := by
 apply named_eval_definable (decodeNat a)
 intro j
 by_cases hjh : j=h
 · subst j
   simpa only [OpenTuring.Store.set,ite_eq_left] using
     (Language.DefinableFunction.projection (L := ℒₛₑₜ) (M := V) (k := 2) 1)
 · by_cases hjd : j=d
   · subst j
     simpa [OpenTuring.Store.set,hjh] using
       (Language.DefinableFunction.projection (L := ℒₛₑₜ) (M := V) (k := 2) 0)
   · simpa [OpenTuring.Store.set,hjh,hjd] using
       (Language.DefinableFunction.const (L := ℒₛₑₜ) (k := 2) (s j))

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun x y : V => x ∈ y)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private lemma eval_under_update (a i : Nat) (ha : a ≠ i) (s : Nat → V) (x y : V) :
    evalCode E a (OpenTuring.Store.set (OpenTuring.Store.set s a x) i y) ↔ evalCode E a (OpenTuring.Store.set s i y) := by
  rw [OpenTuring.Store.set_comm s (a := a) (b := i) ha]
  exact evalCode_self_independent a E _ x

open OpenTuring.GateModel
open OpenTuring.Calculus.SevenHead (natCodes)
open OpenTuring.Calculus.SevenHead.Generic (Codes)

private theorem witnessHull_exists (R : V → V → Prop) (definable : ℒₛₑₜ-relation R)
    (u : V) : ∃ C, WitnessHull R u C := by
  classical
  by_cases h : ∃ v, R u v
  · obtain ⟨v, vr⟩ := h
    obtain ⟨C, start, closed⟩ := OpenTuring.SetTheory.Hulls.binary_pointed_hull R definable u v
    exact ⟨C, fun _ => ⟨v, start vr, vr⟩, closed⟩
  · obtain ⟨C, _, closed⟩ := OpenTuring.SetTheory.Hulls.binary_pointed_hull R definable u u
    exact ⟨C, fun w => (h w).elim, closed⟩

/-- The coded negative-matrix gate holds in every ZF model. -/
theorem negativeMatrixGate_valid (a d h : Nat) (had : a ≠ d) (hah : a ≠ h) (s : Nat → V) :
    evalCode E (negativeMatrixGateCode a d h) s := by
  classical
  simp only [negativeMatrixGateCode, natCodes, Codes.bundle, Codes.eqVac, Codes.memVac,
    Codes.qGate, Codes.gateBody, Codes.witnessesCovered, Codes.matrixOnMembers,
    Codes.hullClosed, Codes.neg,
    evalCode_imp, evalCode_all, evalCode_mem, evalCode_eq,
    evalCode_one_false E (fun x => mem_irrefl x)]
  by_cases distinct : d = h
  · subst h
    let N : V → Prop := fun v => evalCode E a (OpenTuring.Store.set s d v)
    have hr : ℒₛₑₜ-relation (fun (_ : V) v => ¬ N v) := by
      simpa only [N, OpenTuring.Store.set_set] using
        (Language.Definable.not (decoded_relation_definable a d d s))
    obtain ⟨C, start, closed⟩ := witnessHull_exists (fun _ v => ¬ N v) hr (s d)
    simp only [OpenTuring.Store.set_set, OpenTuring.Store.set, had, Ne.symm had, ite_false, ite_true,
      eval_under_update a d had, forall_const, imp_self]
    have covered := (witnessCoverage N C).mpr start
    intro excludes
    apply excludes C covered
    intro z noPred hz
    obtain ⟨_, hn⟩ := (closed z hz).1
    exact hn (noPred z covered)
  · let N := fun v u => evalCode E a (OpenTuring.Store.set (OpenTuring.Store.set s h u) d v)
    have hr : ℒₛₑₜ-relation (fun u v => ¬ N v u) :=
      Language.Definable.not (decoded_relation_definable a h d s)
    obtain ⟨C, start, closed⟩ := witnessHull_exists (fun u v => ¬ N v u) hr (s h)
    simp only [OpenTuring.Store.set_set, OpenTuring.Store.set_shadow, OpenTuring.Store.set, had, hah, Ne.symm had, Ne.symm hah,
      distinct, Ne.symm distinct, ite_false, ite_true,
      evalCode_erase_self_under_two a d h had hah,
      evalCode_erase_self_under_two a h d hah had,
      eval_under_update a d had,
      OpenTuring.Store.set_comm s (a := h) (b := d) (Ne.symm distinct),
      forall_const, imp_self]
    intro excludes
    apply excludes C
    · have covered := (witnessCoverage (fun v => N v (s h)) C).mpr start
      simpa only [N, OpenTuring.Store.set_same] using covered
    · have closure := (matrixHullClosure N C).mpr closed
      simpa only [N, subset_def, OpenTuring.Store.set_comm s (a := h) (b := d) (Ne.symm distinct)] using closure

end OpenTuring.SetTheory.Representation.FoundationBridge
