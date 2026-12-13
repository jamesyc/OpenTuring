module
public import OpenTuring.SetTheory.Rank.FoundationStageFamilies
public import OpenTuring.SetTheory.GateModel.WellFounded

/-! The stage equation forces an entire family of stages into the well-founded
part, even when the ambient model has no Foundation axiom. -/
@[expose] public section
namespace OpenTuring.SetTheory.Rank
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory OpenTuring.GateModel
variable {V : Type} [SetStructure V] [ZFWithoutFoundationWithTransitiveSupersets V] {L : V}

private theorem regular_stages (irrefl : ∀ x : V, x ∉ x) (stages : ∀ a ∈ L, StageEquation L a) :
    InternallyWellFoundedSet L := by
  intro A sub inhabited
  obtain ⟨a₀,first⟩ := inhabited
  obtain ⟨I,inter⟩ := ZFWithoutFoundationWithTransitiveSupersets.sep (fun x : V => ∀ a ∈ A, x ∈ a) (by definability) a₀
  by_contra none
  have allContain (a : V) (ha : a ∈ A) : I ∈ a := by
    have earlier : ∃ b ∈ A, b ∈ a := by
      by_contra notEarlier
      exact none ⟨a,ha,fun b hb h => notEarlier ⟨b,hb,h⟩⟩
    obtain ⟨b,hb,ba⟩ := earlier
    exact (stages a (sub _ ha) I).mpr ⟨b,sub _ hb,ba,fun x hx => ((inter x).mp hx).2 b hb⟩
  exact irrefl I ((inter I).mpr ⟨allContain _ first, allContain⟩)

theorem wellFounded_stage_family (irrefl : ∀ x : V, x ∉ x) (stages : ∀ a ∈ L, StageEquation L a) :
    IsWF L := by
  obtain ⟨U,unionSpec⟩ := ZFWithoutFoundationWithTransitiveSupersets.union L
  have transitive : IsTransSet U := by
    intro x hx y hy
    obtain ⟨a,aL,xa⟩ := (unionSpec x).mp hx
    obtain ⟨b,bL,_,xb⟩ := (stages a aL x).mp xa
    exact (unionSpec y).mpr ⟨b,bL,xb y hy⟩
  have regular : InternallyWellFoundedSet U := by
    intro A sub present
    obtain ⟨S,selected⟩ := ZFWithoutFoundationWithTransitiveSupersets.sep (fun a : V => ∃ x ∈ A, x ∈ a) (by definability) L
    obtain ⟨x,hx⟩ := present
    obtain ⟨a,aL,xa⟩ := (unionSpec x).mp (sub x hx)
    obtain ⟨z,hz,minimal⟩ := regular_stages irrefl stages S (fun b hb => ((selected b).mp hb).1)
      ⟨a,(selected a).mpr ⟨aL,x,hx,xa⟩⟩
    obtain ⟨zL,t,ht,tz⟩ := (selected z).mp hz
    obtain ⟨b,bL,bz,tb⟩ := (stages z zL t).mp tz
    exact ⟨t,ht,fun y hy yt => minimal b ((selected b).mpr ⟨bL,y,hy,tb y yt⟩) bz⟩
  exact IsWF.of_forall_mem fun a aL => IsWF.of_forall_mem fun x xa =>
    ⟨U,(unionSpec x).mpr ⟨a,aL,xa⟩,transitive,regular⟩

end OpenTuring.SetTheory.Rank
