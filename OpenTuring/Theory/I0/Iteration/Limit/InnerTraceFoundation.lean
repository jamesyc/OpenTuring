module
public import OpenTuring.Theory.I0.Iteration.Limit.InnerLimitComparison

public section

open OpenTuring.SetTheory.Classes (class_mem)

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint TransitiveClass)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Collapse OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem serial_part_definable (W C seed : V) :
    ℒₛₑₜ-predicate[V] (fun p => ∃ A, A ⊆ W ∧ p ∈ A ∧
      ∀ a ∈ A, ∃ b ∈ A, InnerHullCompare (fun x y : V => x ∈ y) C seed b a) := by
  have membership : ℒₛₑₜ-relation[V] (fun x y : V => x ∈ y) via “a b. a ∈ b” := .mk fun v => by simp
  letI := (innerHullCompare_defines membership).to_definable
  have relation : ℒₛₑₜ-relation[V] (InnerHullCompare (fun x y : V => x ∈ y) C seed) :=
    DefinableRel₄.comp (P := InnerHullCompare (fun x y : V => x ∈ y)) (DefinableFunction.const C)
      (DefinableFunction.const seed) (DefinableFunction.projection 0) (DefinableFunction.projection 1)
  definability

/-- A set of trace codes well-founded in the constructible model remains
well-founded for every ambient subset. The internal collapse equation
provides a decreasing map even when distinct codes represent one point. -/
theorem inner_trace_wellFounded_absolute {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (W C seed : ConstructiblePoint X) (R : V → V → Prop)
    (reads : ∀ a b : ConstructiblePoint X, a ∈ W → b ∈ W →
      (R a.val b.val ↔ InnerHullCompare (fun p q => p ∈ q) C seed a b))
    (wf : InternallyWellFounded W (InnerHullCompare (fun p q => p ∈ q) C seed)) :
    InternallyWellFounded W.val R := by
  let Point := ConstructiblePoint X
  let E := fun a b : Point => a ∈ b
  have relation : ℒₛₑₜ-relation[Point] (InnerHullCompare E C seed) := by
    have memDef : ℒₛₑₜ-relation[Point] E via “a b. a ∈ b” := .mk fun v => by simp [E]
    letI := (innerHullCompare_defines memDef).to_definable
    exact DefinableRel₄.comp (P := InnerHullCompare E) (DefinableFunction.const C) (DefinableFunction.const seed)
      (DefinableFunction.projection 0) (DefinableFunction.projection 1)
  obtain ⟨g, attempt, dom⟩ := collapse_attempt_exists W _ relation wf
  letI := attempt.function
  have fn : g ∈ (range g) ^ W := by simpa only [dom] using IsFunction.mem_function g
  have raw := (class_function_iff g W (range g)).mp fn
  apply wellFounded_of_membership_ranking raw
  intro a b x y left right edge
  have locate {u v : V} (hit : (⟨u,v⟩ₖ : V) ∈ g.val) := mem_of_mem_functions raw hit
  let lift {A : Point} {u : V} (h : u ∈ A.val) : Point := ⟨u,class_mem A.property h⟩
  let a' := lift (A := W) (locate left).1
  let b' := lift (A := W) (locate right).1
  let x' := lift (A := range g) (locate left).2
  let y' := lift (A := range g) (locate right).2
  have l := (class_entry_iff g a' x').mpr left
  have r := (class_entry_iff g b' y').mpr right
  exact (attempt.equation b' y' r x').mpr ⟨a',(locate left).1,(reads a' b' (locate left).1 (locate right).1).mp edge,l⟩

/-- Membership in the ill-founded part of a bounded family of codes is
absolute, including for a prescribed root. -/
theorem inner_trace_bad_iff_ambient {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (W C seed p : ConstructiblePoint X) (R : V → V → Prop)
    (reads : ∀ a b : ConstructiblePoint X, a ∈ W → b ∈ W →
      (R a.val b.val ↔ InnerHullCompare (fun x y => x ∈ y) C seed a b)) :
    (∃ A, A ⊆ W ∧ p ∈ A ∧ ∀ a ∈ A, ∃ b ∈ A, InnerHullCompare (fun x y => x ∈ y) C seed b a) ↔
      ∃ A, A ⊆ W.val ∧ p.val ∈ A ∧ ∀ a ∈ A, ∃ b ∈ A, R b a := by
  let Point := ConstructiblePoint X
  let E := InnerHullCompare (fun a b : Point => a ∈ b) C seed
  let bad (x : Point) := ∃ A, A ⊆ W ∧ x ∈ A ∧ ∀ a ∈ A, ∃ b ∈ A, E b a
  constructor
  · rintro ⟨A, sub, inside, before⟩
    refine ⟨A.val, (TransitiveClass.subset_iff A W).mp sub, inside, fun x hx => ?_⟩
    let a : Point := ⟨x,class_mem A.property hx⟩
    obtain ⟨b, hb, edge⟩ := before a hx
    exact ⟨b.val,hb,(reads b a (sub b hb) (sub a hx)).mpr edge⟩
  · rintro ⟨A, sub, inside, before⟩
    by_contra no
    let G := sep W (fun x => ¬bad x) (serial_part_definable W C seed).not
    have good {x : Point} : x ∈ G ↔ x ∈ W ∧ ¬bad x := mem_sep_iff
    have wf : InternallyWellFounded G E := by
      intro S subset inhabited
      by_contra none
      obtain ⟨a, ha⟩ := inhabited.nonempty
      apply (good.mp (subset a ha)).2
      refine ⟨S,fun z hz => (good.mp (subset z hz)).1,ha,fun z hz => ?_⟩
      by_contra absent
      exact none ⟨z,hz,fun b hb edge => absent ⟨b,hb,edge⟩⟩
    have raw := inner_trace_wellFounded_absolute G C seed R
      (fun a b ha hb => reads a b (good.mp ha).1 (good.mp hb).1) wf
    have pGood : p ∈ G := good.mpr ⟨sub _ inside,no⟩
    have pop : IsNonempty (A ∩ G.val) := ⟨p.val, mem_inter_iff.mpr ⟨inside,pGood⟩⟩
    obtain ⟨x, hx, minimal⟩ := raw (A ∩ G.val) (fun _ h => (mem_inter_iff.mp h).2) pop
    obtain ⟨xA,xG⟩ := mem_inter_iff.mp hx
    let a : Point := ⟨x,class_mem G.property xG⟩
    obtain ⟨y, yA, edge⟩ := before x xA
    let b : Point := ⟨y,class_mem W.property (sub y yA)⟩
    have bGood : b ∈ G := by
      apply good.mpr
      refine ⟨sub y yA, ?_⟩
      rintro ⟨S, sW, inS, desc⟩
      apply (good.mp (show a ∈ G from xG)).2
      refine ⟨insert a S, ?_, mem_insert.mpr (.inl rfl), ?_⟩
      · intro z hz
        rcases mem_insert.mp hz with rfl | h
        · exact sub x xA
        · exact sW z h
      · intro z hz
        rcases mem_insert.mp hz with rfl | h
        · exact ⟨b,mem_insert.mpr (.inr inS),(reads b a (sub y yA) (sub x xA)).mp edge⟩
        · obtain ⟨v, hv, ev⟩ := desc z h
          exact ⟨v,mem_insert.mpr (.inr hv),ev⟩
    exact minimal y (mem_inter_iff.mpr ⟨yA,bGood⟩) edge

end OpenTuring.Theory.I0.Iteration
