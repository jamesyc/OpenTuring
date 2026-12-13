module
public import OpenTuring.SetTheory.Forcing.Rank.SuccessorTail

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.Forcing
open OpenTuring.SetTheory
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]
variable {Q o A one : V}
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines o a b → Refines o b c → Refines o a c)
variable (refl : ∀ p ∈ Q, Refines o p p) (H : GroundGeneric Q (Refines o))
variable (inQ : one ∈ Q) (top : ∀ p ∈ Q, Refines o p one)

include inQ top in
/-- The two projected generics determine the original successor filter.
A comparison discovered after projection is decided on an initial
condition that can be met while staying in the full generic. -/
theorem successor_generic_iff (G : GroundGeneric (successorPoset Q o A) (Refines (successorOrder Q o A)))
    (initial : ∀ b, H.holds b ↔ b ∈ Q ∧ ∃ p, G.holds p ∧ Refines o (kpair.π₁ p) b)
    {selected : GenericExtension trans H refl → Prop}
    (tail : let N := genericNameModel trans H refl
      ∀ z, selected z ↔ z ∈ N.val A ∧ ∃ a, G.holds a ∧ z ⊆ N.val (kpair.π₂ a))
    {u : V} (hu : u ∈ successorPoset Q o A) :
    G.holds u ↔ H.holds (kpair.π₁ u) ∧ selected ((genericNameModel trans H refl).val (kpair.π₂ u)) := by
  letI := generic_extension_zf trans H refl inQ top
  let P := successorPoset Q o A
  let N := genericNameModel trans H refl
  have inQ' {a : V} (ha : a ∈ P) : kpair.π₁ a ∈ Q := by
    obtain ⟨x,hx,y,_,rfl⟩ := mem_prod_iff.mp (successorPoset_subset _ _ _ a ha)
    simpa only [kpair.π₁_kpair] using hx
  have read := fun {a b : V} (ha : a ∈ P) (hb : b ∈ P) => successorOrder_reads trans refl inQ top ha hb
  constructor
  · intro hold
    have act := (initial _).mpr ⟨inQ' hu,u,hold,refl _ (inQ' hu)⟩
    exact ⟨act,(tail _).mpr ⟨successor_value_mem trans refl H hu act,u,hold,subset_refl _⟩⟩
  · rintro ⟨act,chosen⟩
    obtain ⟨_,v,hv,sub⟩ := (tail _).mp chosen
    obtain ⟨b,hb,decides⟩ := subset_decider trans refl inQ top H _ _ sub
    obtain ⟨c,hc,cb,cu⟩ := H.directed hb act
    obtain ⟨_,s,hs,sc⟩ := (initial c).mp hc
    obtain ⟨w,hw,wv,ws⟩ := G.directed hv hs
    have wp := G.condition _ hw
    have sp := G.condition _ hs
    have vp := G.condition _ hv
    have wc := trans _ (inQ' wp) _ (inQ' sp) _ (H.condition _ hc) ((read wp sp).mp ws).1 sc
    have wb := trans _ (inQ' wp) _ (H.condition _ hc) _ (H.condition _ hb) wc cb
    apply G.weakens hw hu ((read wp hu).mpr ?_)
    exact ⟨trans _ (inQ' wp) _ (H.condition _ hc) _ (inQ' hu) wc cu,fun K wk =>
      subset_trans (decides K (K.weakens wk (H.condition _ hb) wb)) (((read wp vp).mp wv).2 K wk)⟩

end OpenTuring.SetTheory.Forcing
