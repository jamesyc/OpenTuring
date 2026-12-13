module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.Hulls.HullLiftRange

public section


open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Foundation makes a definable membership isomorphism of a transitive
class with itself the identity, even in a nonstandard set model. -/
private theorem fixes_of_definable_class_iso {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)]
    [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (f : Subtype P → Subtype P) (onto : Function.Surjective f)
    (mem_iff : ∀ a b, a ∈ b ↔ f a ∈ f b) (good : V → Prop) (defined : ℒₛₑₜ-predicate[V] good)
    (reads : ∀ a : Subtype P, good a.val ↔ f a = a) (a : Subtype P) : f a = a := by
  by_contra moves
  let T := TransitiveClosure.transClosure ({a.val} : V)
  let bad (x : V) := P x ∧ ¬ good x
  let S := sep T bad ((TransitiveClass.defined (P := P)).and defined.not)
  have member {x : V} : x ∈ S ↔ x ∈ T ∧ P x ∧ ¬ good x := mem_sep_iff
  have aIn : a.val ∈ T := TransitiveClosure.self_subset_transClosure a.val (mem_singleton_iff.mpr rfl)
  letI : IsNonempty S := ⟨a.val, member.mpr ⟨aIn, a.property, fun valid => moves ((reads a).mp valid)⟩⟩
  obtain ⟨x, xIn, minimum⟩ := SetTheory.foundation S
  obtain ⟨xT, xP, xBad⟩ := member.mp xIn
  let p : Subtype P := ⟨x, xP⟩
  have fixed (y : Subtype P) (hy : y ∈ p) : f y = y := by
    apply (reads y).mp
    by_contra no
    have yT := (TransitiveClosure.isTransitive_transClosure (x := ({a.val} : V))).transitive _ xT _ hy
    exact minimum y.val (member.mpr ⟨yT, y.property, no⟩) hy
  apply xBad
  apply (reads p).mpr
  apply mem_ext_iff.mpr
  intro z
  constructor
  · intro hz
    obtain ⟨y, rfl⟩ := onto z
    have hp := (mem_iff y p).mpr hz
    rw [fixed y hp]
    exact hp
  · intro hz
    have mapped := (mem_iff z p).mp hz
    rwa [fixed z hz] at mapped

/-- The lift has exactly the same definable collapse as the inverse
hull collapse, so the finite map commutes with the latter. -/
theorem Witness.hull_uncollapse_commutes {height κ W X U graph history square n crit : V}
    (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n))
    (hn : n ∈ (ω : V)) (j : Witness height crit W X (kpair.π₁ (znth history n)) (kpair.π₂ (znth history n)))
    [classModel : (ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {e : ConstructiblePoint X ≃ FixedHullPoint X history} (elementary : Elementary ((· ∈ ·) : ConstructiblePoint X → ConstructiblePoint X → Prop) (Subtype.val ∘ e))
    (reads : ∀ p, HullCoreAt X history (e p).val.val p.val) (p : ConstructiblePoint X) :
    (e (j.classMap p)).val = j.classMap (e p).val := by
  let Point := ConstructiblePoint X
  let μ := kpair.π₁ (znth history n)
  let seed := kpair.π₂ (znth history n)
  obtain ⟨lift, liftElementary, liftRange, liftReads, liftMoves⟩ :=
    w.hull_uncollapse_lift closed clock pairs onto states hn j elementary reads
  let q (x : Point) : FixedHullPoint X history := ⟨lift x, (liftRange _).mp ⟨x,rfl⟩⟩
  let f := e.symm ∘ q
  have image (x : Point) : (e (f x)).val = lift x := congrArg Subtype.val (e.apply_symm_apply (q x))
  have surjective : Function.Surjective f := by
    intro x
    obtain ⟨y, hy⟩ := (liftRange (e x).val).mpr (e x).property
    have same : q y = e x := Subtype.ext hy
    exact ⟨y, (congrArg e.symm same).trans (e.symm_apply_apply x)⟩
  have respects (a b : Point) : a ∈ b ↔ f a ∈ f b := by
    have transfers := elementary.mem_iff (f a) (f b)
    change f a ∈ f b ↔ (e (f a)).val ∈ (e (f b)).val at transfers
    simp only [image] at transfers
    exact (liftElementary.mem_iff a b).trans transfers.symm
  let good (x : V) := ∃ y, HullLiftAt X history μ seed x y ∧ HullCoreAt X history y x
  have defined : ℒₛₑₜ-predicate[V] good := by
    have liftDef := hullLiftAt_definable X history μ seed
    letI := (hullCoreAt_defines (V := V)).to_definable
    have coreDef : ℒₛₑₜ-relation[V] (HullCoreAt X history) :=
      DefinableRel₄.comp (P := HullCoreAt) (DefinableFunction.const X) (DefinableFunction.const history)
        (DefinableFunction.projection 0) (DefinableFunction.projection 1)
    exact Definable.exs (R := fun v y => HullLiftAt X history μ seed (v 0) y ∧ HullCoreAt X history y (v 0))
      ((liftDef.retraction ![1,0]).and coreDef)
  have point (a : Point) : good a.val ↔ f a = a := by
    constructor
    · rintro ⟨y, liftAt, atA⟩
      have known := (Collapse.LocalCollapseAt.source atA).constructible
      let b : Point := ⟨y, known⟩
      have same : lift a = b := (liftReads a b).mp liftAt
      have inv : b.val = (e a).val.val := (w.hull_uncollapse_iff closed clock pairs onto states reads a y).mp atA
      exact e.injective (Subtype.ext ((image a).trans (same.trans (Subtype.ext inv))))
    · intro hf
      have same : (e a).val = lift a := by simpa only [hf] using image a
      exact ⟨(lift a).val, (liftReads a (lift a)).mpr rfl, same ▸ reads a⟩
  have same (x : Point) : (e x).val = lift x := by
    have fixed := fixes_of_definable_class_iso f surjective respects good defined point x
    simpa only [fixed] using image x
  exact (same (j.classMap p)).trans (liftMoves p)

end OpenTuring.Theory.I0.Iteration
