module
public import I0_387.Source.Sentences
public import OpenTuring.SetTheory.Choice.DirectedFamilies
public import OpenTuring.SetTheory.GateModel.ZFModel
public import OpenTuring.SetTheory.Rank.WellFoundedStages

@[expose] public section
namespace I0_387.Source
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory OpenTuring.GateModel OpenTuring.SetTheory.Rank
variable {V : Type} [SetStructure V] [ZFWithoutFoundationWithTransitiveSupersets V]
local notation "W" => WFPart V
local notation "E" => (fun x y : V => x ∈ y)
local notation "EW" => (fun x y : W => x ∈ y)

theorem wf_subset (a b : W) : subset EW a b ↔ subset E a.val b.val :=
  ⟨fun h z hz => h ⟨z,a.property.mem hz⟩ hz, fun h z => h z.val⟩

theorem wf_choice (h : choiceSpec E) : choiceSpec EW := by
  intro t a grow member
  obtain ⟨b,ab,sub,directed⟩ := h t.val a.val (fun x hx => by
    let x' : W := ⟨x,t.property.mem hx⟩
    obtain ⟨y,yt,xy,s⟩ := grow x' hx
    exact ⟨y.val,yt,xy,(wf_subset x' y).mp s⟩) member
  let b' : W := ⟨b, IsWF.of_forall_mem fun z hz => t.property.mem (sub z hz)⟩
  refine ⟨b',ab,(wf_subset b' t).mpr sub, fun p hp q hq => ?_⟩
  obtain ⟨r,rb,pr,qr⟩ := directed p.val hp q.val hq
  exact ⟨⟨r,b'.property.mem rb⟩,rb,pr,qr⟩

theorem wf_stage {d : V} (irrefl : ∀ x : V, x ∉ x) (st : stage E d) :
    ∃ d' : W, d'.val = d ∧ stage EW d' := by
  obtain ⟨L,dL,allStages⟩ := st
  have eqs (a : V) (h : a ∈ L) : StageEquation L a := by
    apply (stageClosure_iff_equation L a).mp
    intro x hx
    obtain ⟨b,bL,reads⟩ := allStages a h x hx
    exact ⟨b,bL,fun y hy => (reads y).1 hy,fun y hy => (reads y).2 hy⟩
  let family : W := ⟨L,wellFounded_stage_family irrefl eqs⟩
  refine ⟨⟨d,family.property.mem dL⟩,rfl,family,dL,fun a ha x hx => ?_⟩
  obtain ⟨b,bL,reads⟩ := allStages a.val ha x.val hx
  let b' : W := ⟨b,family.property.mem bL⟩
  exact ⟨b',bL,fun y => ⟨(reads y.val).1,fun s => (reads y.val).2 ((wf_subset y b').mp s)⟩⟩

end I0_387.Source
