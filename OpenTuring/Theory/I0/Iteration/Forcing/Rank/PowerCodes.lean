module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.PowerPresentation
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.ResidualColumns

public section

open OpenTuring.OmegaInterpretation
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.SetAssignments (at_defines at_iff_mem_kpair)
open OpenTuring.SetTheory.Graphs (atDef)
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A ground relation on indices and conditions codes a subset of
the indexed range. A generic weight selects an index, and the chart
sends that index to the requested element. -/
noncomputable def weightedImage (X E G D : V) : V :=
  sep X (fun y => ∃ a p : V, p ∈ G ∧ (⟨a,p⟩ₖ : V) ∈ D ∧ (⟨a,y⟩ₖ : V) ∈ E) (by definability)

theorem weightedImage_reads (X E G D y : V) :
    y ∈ weightedImage X E G D ↔ y ∈ X ∧
      ∃ a p : V, p ∈ G ∧ (⟨a,p⟩ₖ : V) ∈ D ∧ (⟨a,y⟩ₖ : V) ∈ E := mem_sep_iff

def weightedImageDef : SetTheorySemisentence 5 :=
  “S X E G D. ∀ y, y ∈ S ↔ y ∈ X ∧ ∃ a, ∃ p ∈ G, !atDef D a p ∧ !atDef E a y”

theorem weightedImage_defines : ℒₛₑₜ-function₄[V] weightedImage via weightedImageDef := by
  refine .mk fun v => ?_
  rw [mem_ext_iff]
  simp [weightedImageDef,weightedImage,mem_sep_iff,OpenTuring.SetTheory.Coding.SetAssignments.at_defines.iff,at_iff_mem_kpair,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

variable [Countable V] {P o one : V}
/-- Every subset of a surjectively presented set has a ground decision
relation. The pool of these relations is a single power set, independent
of the ranks of the check names for the inputs. -/
theorem weightedImage_covers (law : Iteration.OrderLaws P o one) (H : GroundGeneric P (Refines o))
    (T : V) (G X E : GenericExtension law.2.1 H law.1)
    (filter : ∀ u, u ∈ G ↔ ∃ p, H.holds p ∧ u = check law.2.1 H law.1 one p)
    (fn : letI := generic_extension_zf law.2.1 H law.1 law.2.2.1 law.2.2.2
      E ∈ X ^ (check law.2.1 H law.1 one T)) (onto : letI := generic_extension_zf law.2.1 H law.1 law.2.2.1 law.2.2.2
      range E = X) :
    letI := generic_extension_zf law.2.1 H law.1 law.2.2.1 law.2.2.2
    let f := check law.2.1 H law.1 one
    ∀ z ⊆ X, ∃ D ⊆ T ×ˢ P, z = weightedImage X E G (f D) := by
  letI := generic_extension_zf law.2.1 H law.1 law.2.2.1 law.2.2.2
  let M := GenericExtension law.2.1 H law.1
  let j := checkEmbedding law.2.1 H law.1 law.2.2.1 law.2.2.2
  let f := j.toEmbedding
  let N := genericNameModel law.2.1 H law.1
  dsimp only
  intro z sub
  let selects (a : M) := value E a ∈ z
  have d : ℒₛₑₜ-predicate[M] selects := by unfold selects; definability
  let S := sep (f T) selects d
  obtain ⟨v,name⟩ := N.onto S
  obtain ⟨D,small,reads⟩ := Iteration.selection_weights (Q := P) (oq := o) T one one v
  have chosen (a : V) (ha : a ∈ T) : value E (f a) ∈ z ↔ ∃ p, H.holds p ∧ (⟨a,p⟩ₖ : V) ∈ D := by
    have select : f a ∈ N.val v ↔ value E (f a) ∈ z := name ▸ (mem_sep_iff.trans (and_iff_right ((j.mem_iff _ _).mpr ha)))
    have truth := generic_below_truth law.2.1 law.1 H (.mem 0 1 : Formula 2) ![checkName one a,v]
    constructor
    · intro az
      obtain ⟨p,gp,force⟩ := truth.mp (select.mpr az)
      have hp := H.condition _ gp
      exact ⟨p,gp,(reads a p).mpr ⟨ha,hp,law.2.2.2 p hp,force⟩⟩
    · rintro ⟨p,gp,edge⟩
      exact select.mp (truth.mpr ⟨p,gp,((reads a p).mp edge).2.2.2⟩)
  letI := IsFunction.of_mem fn
  refine ⟨D,small,mem_ext_iff.mpr (fun y => ?_)⟩
  change y ∈ z ↔ y ∈ sep X _ _
  rw [mem_sep_iff]
  constructor
  · intro yz
    obtain ⟨a,ay⟩ := mem_range_iff.mp (onto.symm ▸ sub y yz)
    obtain ⟨x,hx,rfl⟩ := (j.mem_image_iff a T).mp (mem_of_mem_functions fn ay).1
    obtain ⟨p,gp,edge⟩ := (chosen x hx).mp ((value_of_entry ay).symm ▸ yz)
    exact ⟨sub y yz,f x,f p,(filter _).mpr ⟨p,gp,rfl⟩,(j.edge_iff D x p).mpr edge,ay⟩
  · rintro ⟨_,a,p,pg,edge,ay⟩
    obtain ⟨x,hx,rfl⟩ := (j.mem_image_iff a T).mp (mem_of_mem_functions fn ay).1
    obtain ⟨r,hr,rfl⟩ := (filter p).mp pg
    exact value_of_entry ay ▸ (chosen x hx).mpr ⟨r,hr,(j.edge_iff D _ _).mp edge⟩

end OpenTuring.SetTheory.Forcing
