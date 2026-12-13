module
public import OpenTuring.Arithmetic.OmegaZFC
public import OpenTuring.SetTheory.ExpandedZFC
public import OpenTuring.SetTheory.Classes.DefinableMinima

open OpenTuring.Logic.Membership

/-! The amenable-order expansion of a countable ZFC model. -/
@[expose] public section

namespace OpenTuring.SquareRepresentation.SetContextWithChoice.OrdinaryContext

open OpenTuring.Calculus.RelationEquations

open OpenTuring.Logic.FirstOrder Expanded
variable {V : Type} {E : V → V → Prop} (h : ZFCModel E) (inh : Nonempty V)

local notation "K" => underlying h inh

theorem generic_minimum (L : OpenTuring.SetTheory.Forcing.Language (K).forcingSemantics) (G : GenericOrder K)
    {w : V} (omega : OpenTuring.SetTheory.Arithmetic.Omega E w) (regular : (K).Regular) :
    ClassMinimum E G.order := by
  let N := underlying h inh
  refine ⟨?_,?_⟩
  · rintro x y ⟨p,pIn,xy⟩ ⟨q,qIn,yx⟩
    obtain ⟨r,rIn,fromP,fromQ⟩ := G.directed p q pIn qIn
    obtain ⟨a,s,edge,valid,xIn,yIn,connected⟩ := N.orderEdge_larger fromP xy
    have other := (N.orderEdge_at valid yIn xIn).mp (N.orderEdge_larger fromQ yx)
    exact OpenTuring.SetTheory.Membership.WellOrderOn.asymm valid.order xIn yIn connected other
  · intro r described x inhabited
    obtain ⟨y,hy⟩ := inhabited
    obtain ⟨p,pIn,a,s,relation,valid,containsY⟩ := G.covers omega regular y (covers_ground_definable h inh y)
    obtain ⟨subset,spec⟩ := generic_separation h inh L G omega regular described.converse s x
    have sub : OpenTuring.SetTheory.Membership.Subset N.mem subset s := fun z hz => ((spec z).mp hz).1
    obtain ⟨z,hz,least⟩ := valid.order.least subset sub ⟨y,(spec y).mpr ⟨containsY,hy⟩⟩
    obtain ⟨zIn,zWitness⟩ := (spec z).mp hz
    refine ⟨z,zWitness,fun t ht => ?_⟩
    classical
    by_cases inner : E t s
    · exact (least t ((spec t).mpr ⟨inner,ht⟩)).elim Or.inl
        (fun e => Or.inr ((G.order_agrees pIn valid zIn inner).mpr e))
    · obtain ⟨q,qIn,cover⟩ := G.covers omega regular t (covers_ground_definable h inh t)
      obtain ⟨p',p'In,toP,toQ⟩ := G.directed p q pIn qIn
      obtain ⟨b,larger,g,cond,tIn⟩ := N.covers_larger toQ cover
      have extension := N.refines_transport valid cond toP
      have zThere := N.rank_subset valid.ranked cond.ranked extension.height z zIn
      exact Or.inr ⟨p',p'In,b,larger,g,cond,zThere,tIn,extension.initial z zIn t tIn inner⟩

include h inh in
/-- A countable membership model has an expansion by a global order
admitting definable minima and expanded Separation and Replacement.
The membership structure remains the original model. -/
theorem amenable_global_order (enumerated : Listing V) :
    ∃ G : V → V → Prop, OpenTuring.SetTheory.Membership.ModelWithSchemas (ZFCModel E) E (Binary E G) ∧ ClassMinimum E G := by
  let env := fun _ : Nat => Classical.choice inh
  obtain ⟨w,omega⟩ := h.zf.omega env
  have regular : (K).Regular := fun set nonempty => h.zf.foundation env set nonempty
  obtain ⟨L⟩ := forcing_language_exists h inh
  obtain ⟨G⟩ := (K).generic_exists enumerated
  exact ⟨G.order,generic_class_axioms h inh L G omega regular,generic_minimum h inh L G omega regular⟩

end OpenTuring.SquareRepresentation.SetContextWithChoice.OrdinaryContext
