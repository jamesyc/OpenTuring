module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.Limit.DiagonalTrace

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint)

namespace OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy
open OpenTuring.FirstOrder.MembershipFragment (Elementary Formula)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem common_witness_time {k : Nat} (P : Fin k → V → Prop) (late : ∀ i, EventuallyOnOmega (P i)) :
    EventuallyOnOmega (fun m => ∀ i, P i m) := by
  induction k with
  | zero => exact ⟨0,zero_mem_ω,fun _ _ _ i => i.elim0⟩
  | succ k ih =>
    have tail := ih (fun i => P i.succ) (fun i => late i.succ)
    exact ((late 0).and tail).mono fun _ _ h i => Fin.cases h.1 h.2 i

variable {height κ W X U graph history square : V}
variable (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
variable (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
variable (each : ∀ i ∈ (ω : V), IterationState height W X (znth history i) ∧ Advances X (znth history i) (znth history (SetTheory.succ i)))
include w closed clock pairs onto each

private theorem Witness.diagonal_at_tuple {k : Nat} (xs ys : Fin k → V)
    (edges : ∀ i, DiagonalAt X history (xs i) (ys i)) :
    ∃ n ∈ (ω : V), ∃ u v : Fin k → ConstructiblePoint X, ∀ i,
      LimitValueAt X history n (u i).val (xs i) ∧ MapAt X (kpair.π₁ (znth history n)) (u i).val (v i).val ∧
      LimitValueAt X history n (v i).val (ys i) := by
  let P (i : Fin k) (n : V) := ∃ a b, LimitValueAt X history n a (xs i) ∧
    MapAt X (kpair.π₁ (znth history n)) a b ∧ LimitValueAt X history n b (ys i)
  have eventually (i : Fin k) : EventuallyOnOmega (P i) := by
    obtain ⟨n,hn,a,b,left,step,right⟩ := edges i
    exact ⟨n,hn,w.diagonal_at_later closed clock pairs onto each hn left step right⟩
  obtain ⟨n,hn,values⟩ := (common_witness_time P eventually).witness
  have point {a x : V} (edge : LimitValueAt X history n a x) : RelativeConstructible X a := by
    obtain ⟨_,p,_⟩ := edge
    simpa only [kpair.π₂_kpair] using p.2.nodes.1.2.2
  choose u v h using values
  exact ⟨n,hn,fun i => ⟨u i,point (h i).1⟩,fun i => ⟨v i,point (h i).2.2⟩,h⟩

theorem Witness.diagonal_image {x : V} (hx : AmbientCollapsed X history x) :
    ∃ y, AmbientCollapsed X history y ∧ DiagonalAt X history x y := by
  let states := fun n hn => (each n hn).1
  obtain ⟨p,atX⟩ := hx
  obtain ⟨shape,hn,known⟩ := atX.node.1
  let n := kpair.π₁ p
  let a : ConstructiblePoint X := ⟨kpair.π₂ p,known⟩
  let state := (states n hn).2.choose_spec
  let b := state.classMap a
  have self := w.ambient_limit_reads_self closed clock pairs onto states atX.node
  have left : LimitValueAt X history n a.val x :=
    ⟨p,(congrArg (fun r => AmbientLimitAt X history r p) shape).mp self,atX⟩
  obtain ⟨j,reads,_⟩ := w.first_limit_elementary closed clock pairs onto each hn
  exact ⟨(j b).val,(j b).property,n,hn,a.val,b.val,left,state.classMap_at a,(reads b _).mpr rfl⟩

/-- Any finite vector of diagonal edges preserves the truth of each
membership formula. In particular the relation is single-valued. -/
theorem Witness.diagonal_truth {k : Nat} (φ : Formula k) (xs ys : Fin k → Subtype (AmbientCollapsed X history))
    (edges : ∀ i, DiagonalAt X history (xs i).val (ys i).val) :
    φ.eval (· ∈ ·) xs ↔ φ.eval (· ∈ ·) ys := by
  obtain ⟨n,hn,u,v,atTime⟩ := w.diagonal_at_tuple closed clock pairs onto each _ _ edges
  let state := (each n hn).1.2.choose_spec
  obtain ⟨j,reads,elementary⟩ := w.first_limit_elementary closed clock pairs onto each hn
  have input : j ∘ u = xs := funext fun i => Subtype.ext ((reads (u i) _).mp (atTime i).1).symm
  have step : state.classMap ∘ u = v := funext fun i => Subtype.ext (state.classMap_value _ _ (atTime i).2.1)
  have output : j ∘ v = ys := funext fun i => Subtype.ext ((reads (v i) _).mp (atTime i).2.2).symm
  have one := elementary φ u
  have two := state.classMap_elementary φ u
  have three := elementary φ v
  rw [input] at one
  rw [step] at two
  rw [output] at three
  exact one.symm.trans (two.trans three)

theorem Witness.diagonal_elementary :
    ∃ J : Subtype (AmbientCollapsed X history) → Subtype (AmbientCollapsed X history),
      Elementary (· ∈ ·) J ∧ ∀ x y, DiagonalAt X history x.val y ↔ y = (J x).val := by
  let Model := Subtype (AmbientCollapsed X history)
  let output (x : Model) := w.diagonal_image closed clock pairs onto each x.property
  let J (x : Model) : Model := ⟨Classical.choose (output x),(Classical.choose_spec (output x)).1⟩
  have atJ (x : Model) : DiagonalAt X history x.val (J x).val := (Classical.choose_spec (output x)).2
  refine ⟨J, fun φ args => w.diagonal_truth closed clock pairs onto each φ args (J ∘ args) (fun i => atJ (args i)),fun x y => ?_⟩
  constructor
  · intro edge
    have known : AmbientCollapsed X history y := by
      obtain ⟨_,_,_,_,_,_,p,_,hit⟩ := edge
      exact ⟨p,hit⟩
    let z : Model := ⟨y,known⟩
    have allEdges (i : Fin 2) : DiagonalAt X history (![x,x] i).val (![z,J x] i).val := by
      fin_cases i
      · exact edge
      · exact atJ x
    have test := w.diagonal_truth closed clock pairs onto each (.eq 0 1) ![x,x] ![z,J x] allEdges
    exact congrArg Subtype.val (test.mp rfl)
  · rintro rfl
    exact atJ x

end OpenTuring.Theory.I0.Iteration
