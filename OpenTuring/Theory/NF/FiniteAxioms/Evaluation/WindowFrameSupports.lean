module
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MixedWindow
public import OpenTuring.Theory.NF.FiniteAxioms.Evaluation.MarkerColors
public import OpenTuring.SetTheory.Supported.FourLevelFrameActions
import Mathlib.Tactic.FinCases

/-! The two actual selected four-level supports produce one finite
support for the mixed graph. The lower support is raised through the
adjacent derivative and then united with the upper support. -/
@[expose] public section
namespace OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Order OpenTuring.SetTheory.Supported
open OpenTuring.SetTheory.Supported.Tower OpenTuring.SetTheory.Actions
open OpenTuring.SetTheory.Recursion
open OpenTuring.OmegaInterpretation (arithmeticTranslation)
open scoped FFL.FirstOrder.Arithmetic

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} {ladder : ClosedLadder order} {top : Ordinal V}
local notation "N" => arithmeticTranslation.Model V
attribute [local irreducible] arithmeticTranslation
variable {placement : V} {base : arithmeticTranslation.Model V}

noncomputable def frameAt (ladder : ClosedLadder order) (top : Ordinal V)
    (placement : V) (base object : N) (index : Fin 2) : V :=
  MarkerColors.frameContext (SupportedAlgebra.algebra ladder top)
    placement object.val (position base (index.val+1)).val

theorem frameAt_eq (object : N) (index : Fin 2) :
    frameAt ladder top placement base object index =
      FourLevelFrame.encode (fun i : Fin 4 => level placement base (index.val+i.rev.val))
        (evalAt ladder top placement base object (index.val+1)) := by
  unfold frameAt MarkerColors.frameContext position
  rw [NaturalOffsets.shift_fixed_of_int base (index.val+1) (index.val+3) 2 (by omega),
    NaturalOffsets.shift_fixed_of_int base (index.val+1) (index.val+2) 1 (by omega),
    NaturalOffsets.shift_fixed_of_int base (index.val+1) index.val (-1) (by omega)]
  change FourLevelFrame.encode
    ![level placement base (index.val+3),level placement base (index.val+2),
      level placement base (index.val+1),level placement base index.val]
    (evalAt ladder top placement base object (index.val+1)) = _
  congr 1
  funext i
  fin_cases i <;> rfl

theorem frame_height (object : N) (index : Fin 2) :
    FourLevelFrame.height (frameAt ladder top placement base object index) =
      level placement base (index.val+3) := by
  rw [frameAt_eq]
  exact FourLevelFrame.height_encode_reverse (fun i : Fin 4 => level placement base (index.val+i.val)) _

theorem frame_members (object : N) (index : Fin 2) :
    FourLevelFrame.members ladder top (frameAt ladder top placement base object index) =
      membersAt ladder top placement base object index.val := by
  rw [frameAt_eq]
  exact FourLevelFrame.members_encode_reverse ladder top
    (fun i : Fin 4 => level placement base (index.val+i.val))
    (evalAt ladder top placement base object (index.val+1))

theorem Window.frame_valid (window : Window top placement base) (object : N) (index : Fin 2) :
    FourLevelFrame.Valid ladder top (frameAt ladder top placement base object index) := by
  rw [frameAt_eq]
  apply FourLevelFrame.valid_encode
  · intro i
    exact window.bounded _ (window.inside (index.val+i.rev.val) (by omega))
  · intro i
    exact window.proper _ (window.inside (index.val+i.rev.val) (by omega))
  · intro i
    have adjacent : index.val+i.castSucc.rev.val = (index.val+i.succ.rev.val)+1 := by
      simp only [Fin.val_rev,Fin.val_castSucc,Fin.val_succ]
      omega
    rw [adjacent]
    exact window.increasing ⟨index.val+i.succ.rev.val,by
      simp only [Fin.val_rev,Fin.val_succ]
      omega⟩
  · exact window.eval_typed object ⟨index.val+1,by omega⟩

def FrameMembersSupported (ladder : ClosedLadder order) (top : Ordinal V)
    (placement : V) (base object : N) (index : Fin 2) : Prop :=
  ∀ member ∈ FourLevelFrame.members ladder top (frameAt ladder top placement base object index),
    Supports (automorphisms (pool ladder top) (books ladder top)
      (FourLevelFrame.height (frameAt ladder top placement base object index)))
      (fun moving => FourLevelFrame.memberAction ladder top
        (frameAt ladder top placement base object index) moving member = member)
      (FourLevelFrame.base ladder top (frameAt ladder top placement base object index))

theorem Window.frame_support_finite (window : Window top placement base) (object : N) (index : Fin 2) :
    InternallyFinite (FourLevelFrame.base ladder top (frameAt ladder top placement base object index)) :=
  ((window.frame_valid object index).base_spec ladder top).2.1

theorem Window.frame_support_typed (window : Window top placement base) (object : N) (index : Fin 2) :
    FourLevelFrame.base ladder top (frameAt ladder top placement base object index) ⊆
      tokens (pool ladder top) (level placement base (index.val+3)) := by
  intro token member
  have typed := ((window.frame_valid object index).base_spec ladder top).1.1 token member
  rw [frame_height] at typed
  exact (mem_tokens ..).mpr typed

theorem Window.frame_members_fixed (window : Window top placement base) (object : N) (index : Fin 2)
    (supported : FrameMembersSupported ladder top placement base object index)
    {moving : V} (movingIn : moving ∈ automorphisms (pool ladder top) (books ladder top)
      (level placement base (index.val+3)))
    (fixed : Fixes moving (FourLevelFrame.base ladder top (frameAt ladder top placement base object index))) :
    Fixes (chainObjectMaps ladder top (fun i : Fin 4 => level placement base (index.val+i.val)) moving 0)
      (membersAt ladder top placement base object index.val) := by
  have valid := window.frame_valid (ladder := ladder) object index
  unfold FrameMembersSupported at supported
  rw [frameAt_eq] at valid supported fixed
  have result := FourLevelFrame.Valid.members_fixed ladder top
    (levels := fun i : Fin 4 => level placement base (index.val+i.val)) valid supported movingIn fixed
  simpa only [←frameAt_eq (ladder := ladder) (top := top) (placement := placement) (base := base) object index,
    frame_members] using result

theorem Window.mixed_support_of_frames (window : Window top placement base) (object : N)
    (upper : FrameMembersSupported ladder top placement base object 1)
    (lower : FrameMembersSupported ladder top placement base object 0) :
    MixedSupport ladder top placement base object := by
  let upperSupport := FourLevelFrame.base ladder top (frameAt ladder top placement base object 1)
  let lowerSupport := FourLevelFrame.base ladder top (frameAt ladder top placement base object 0)
  let raised := raiseSupport (pool ladder top) (level placement base 3) (level placement base 4) lowerSupport
  have upperFinite : InternallyFinite upperSupport := window.frame_support_finite object 1
  have lowerFinite : InternallyFinite lowerSupport := window.frame_support_finite object 0
  have upperTyped : upperSupport ⊆ tokens (pool ladder top) (level placement base 4) := window.frame_support_typed object 1
  have lowerTyped : lowerSupport ⊆ tokens (pool ladder top) (level placement base 3) := window.frame_support_typed object 0
  have raisedFinite : InternallyFinite raised := raiseSupport_finite (ladder.closed top)
    (index_in_pool ladder top (window.slice.bounded 4)) (top.succ.ordinal.of_mem (window.slice.bounded 4))
    (window.increasing 3) lowerFinite lowerTyped
  have raisedTyped : raised ⊆ tokens (pool ladder top) (level placement base 4) :=
    raiseSupport_typed (ladder.closed top) (index_in_pool ladder top (window.slice.bounded 4))
      (top.succ.ordinal.of_mem (window.slice.bounded 4)) (window.increasing 3)
  have lowerRaised : Supports (automorphisms (pool ladder top) (books ladder top) (level placement base 4))
      (fun moving => Fixes (chainObjectMaps ladder top (fun i : Fin 4 => level placement base i.val)
        (derivative (pool ladder top) (level placement base 3) (level placement base 4) moving) 0)
        (membersAt ladder top placement base object 0)) raised := by
    apply supports_raise (pool := pool ladder top) (books := books ladder top)
      (old := level placement base 3) (level := level placement base 4) (points := lowerSupport)
      (H := fun moving => Fixes (chainObjectMaps ladder top (fun i : Fin 4 => level placement base i.val) moving 0)
        (membersAt ladder top placement base object 0))
      (ladder.closed top) (index_in_pool ladder top (window.slice.bounded 4))
      (top.succ.ordinal.of_mem (window.slice.bounded 4)) (window.increasing 3) lowerTyped
    intro moving movingIn fixed
    simpa only [Fin.val_zero,Nat.zero_add] using window.frame_members_fixed object 0 lower movingIn fixed
  refine ⟨upperSupport ∪ raised,upperFinite.union raisedFinite,?_,?_⟩
  · intro token member
    exact (mem_union_iff.mp member).elim (upperTyped token) (raisedTyped token)
  · intro moving movingIn fixed
    constructor
    · have upperFixed := window.frame_members_fixed object 1 upper movingIn
        (fixed.mono (fun _ member => mem_union_iff.mpr (.inl member)))
      have mapRead : chainObjectMaps ladder top (fun i : Fin 5 => level placement base i.val) moving 1 =
          chainObjectMaps ladder top (fun i : Fin 4 => level placement base (i.val+1)) moving 0 :=
        chainObjectMaps_tail ladder top (fun i : Fin 5 => level placement base i.val) moving (0 : Fin 4)
      rw [mapRead]
      simpa only [Fin.val_one,Fin.val_succ,Nat.add_comm] using upperFixed
    · have lowerFixed := lowerRaised moving movingIn
        (fixed.mono (fun _ member => mem_union_iff.mpr (.inr member)))
      have mapRead : chainObjectMaps ladder top (fun i : Fin 5 => level placement base i.val) moving 0 =
          chainObjectMaps ladder top (fun i : Fin 4 => level placement base i.val)
            (derivative (pool ladder top) (level placement base 3) (level placement base 4) moving) 0 :=
        chainObjectMaps_prefix ladder top (fun i : Fin 5 => level placement base i.val) moving (0 : Fin 4)
      rw [mapRead]
      exact lowerFixed

end OpenTuring.Theory.NF.FiniteAxioms.Evaluation.SupportedWindow
