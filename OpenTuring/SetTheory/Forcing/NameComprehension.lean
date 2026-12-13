module
public import OpenTuring.SetTheory.Forcing.GroundTruth
public import OpenTuring.SetTheory.Graphs.BoundedRelation

public section
namespace OpenTuring.SetTheory.Forcing
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Graphs

variable {V M : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [SetStructure M]

/-- The name model uses ground sets of pairs of names and conditions.
The membership clause also ignores entries with inactive conditions. -/
structure NameModel (Q order : V) (M : Type) [SetStructure M] where
  generic : GroundGeneric Q (fun p q : V => (⟨p,q⟩ₖ : V) ∈ order)
  val : V → M
  onto : Function.Surjective val
  members : ∀ z a, z ∈ val a ↔ ∃ b p, (⟨b,p⟩ₖ : V) ∈ a ∧ generic.holds p ∧ val b = z
  language : AtomicLanguage
  truth : ∀ {n : Nat} (φ : Formula n) (v : Fin n → V), φ.eval (· ∈ ·) (val ∘ v) ↔
    ∃ p, generic.holds p ∧ language.Forces Q order p φ v

variable {Q order : V} (N : NameModel Q order M)

private theorem force_at {n : Nat} (φ : Formula (n+1)) (v : Fin n → V) :
    ℒₛₑₜ-relation[V] (fun a p => N.language.Forces Q order p φ (a :> v)) := by
  let slots : Fin ((n+1)+3) → SetTheorySemiterm V 2 := &Q :> &order :> #1 :> #0 :> fun i => &(v i)
  refine ⟨(Rew.embSubsts slots) ▹ N.language.translate φ,fun e => ?_⟩
  rw [Semiformula.eval_embSubsts]
  have env : Semiterm.val e id ∘ slots = Q :> order :> e 1 :> e 0 :> v := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases with
        | zero => rfl
        | succ i => cases i using Fin.cases <;> rfl
  rw [env]
  rfl

/-- Separation on B × Q produces a ground name for all values in B
that satisfy the given first-order formula in the generic model. -/
theorem NameModel.comprehension_name (B : V) {n : Nat} (φ : Formula (n+1)) (v : Fin n → V) :
    ∃ s ⊆ B ×ˢ Q, ∀ z : M, z ∈ N.val s ↔ (∃ a ∈ B, N.val a = z) ∧
      φ.eval (· ∈ ·) (Fin.cases z (N.val ∘ v)) := by
  let F (a p : V) := N.language.Forces Q order p φ (a :> v)
  let d := force_at N φ v
  let s := boundedRelationGraph B Q F d
  have atS (a p : V) : (⟨a,p⟩ₖ : V) ∈ s ↔ a ∈ B ∧ p ∈ Q ∧ F a p := boundedRelationGraph_reads
  have evaluates (a : V) : φ.eval (· ∈ ·) (Fin.cases (N.val a) (N.val ∘ v)) ↔ ∃ p, N.generic.holds p ∧ F a p := by
    have env : N.val ∘ (a :> v) = Fin.cases (N.val a) (N.val ∘ v) := by funext i; cases i using Fin.cases <;> rfl
    rw [← env]
    exact N.truth φ (a :> v)
  refine ⟨s,fun p hp => (mem_boundedRelationGraph.mp hp).1,fun z => ?_⟩
  rw [N.members]
  constructor
  · rintro ⟨a,p,entry,hp,rfl⟩
    obtain ⟨ha,_,forced⟩ := (atS a p).mp entry
    exact ⟨⟨a,ha,rfl⟩,(evaluates a).mpr ⟨p,hp,forced⟩⟩
  · rintro ⟨⟨a,ha,rfl⟩,satisfied⟩
    obtain ⟨p,hp,forced⟩ := (evaluates a).mp satisfied
    exact ⟨a,p,(atS a p).mpr ⟨ha,N.generic.condition _ hp,forced⟩,hp,rfl⟩

/-- Every subset of the value of a name has a name drawn from the
ground powerset of dom(x) × Q. -/
theorem NameModel.subset_name (ext : ∀ a b : M, (∀ z : M, z ∈ a ↔ z ∈ b) → a = b)
    (x : V) (y : M) (sub : ∀ z : M, z ∈ y → z ∈ N.val x) :
    ∃ s ∈ ℘ (domain x ×ˢ Q), N.val s = y := by
  obtain ⟨v,rfl⟩ := N.onto y
  obtain ⟨s,small,reads⟩ := N.comprehension_name (domain x) (.mem 0 1 : Formula 2) ![v]
  refine ⟨s,mem_power_iff.mpr small,ext _ _ fun z => ?_⟩
  have test : z ∈ N.val s ↔ (∃ a ∈ domain x, N.val a = z) ∧ z ∈ N.val v := reads z
  refine test.trans ⟨And.right,fun member => ?_⟩
  obtain ⟨a,p,entry,_,eq⟩ := (N.members z x).mp (sub z member)
  exact ⟨⟨a,mem_domain_of_kpair_mem entry,eq⟩,member⟩

include N in
theorem NameModel.powerset (ext : ∀ a b : M, (∀ z : M, z ∈ a ↔ z ∈ b) → a = b) (x : M) :
    ∃ P : M, ∀ y : M, y ∈ P ↔ ∀ z : M, z ∈ y → z ∈ x := by
  obtain ⟨a,rfl⟩ := N.onto x
  let subset : Formula 2 := (.imp (.mem 0 1) (.mem 0 2) : Formula 3).universal
  obtain ⟨P,_,reads⟩ := N.comprehension_name (℘ (domain a ×ˢ Q)) subset ![a]
  refine ⟨N.val P,fun y => ?_⟩
  have test : y ∈ N.val P ↔ (∃ b ∈ ℘ (domain a ×ˢ Q), N.val b = y) ∧ ∀ z : M, z ∈ y → z ∈ N.val a := by
    apply (reads y).trans
    apply and_congr_right
    intro _
    change ((.imp (.mem 0 1) (.mem 0 2) : Formula 3).universal.eval (· ∈ ·) _) ↔ _
    rw [Formula.eval_universal]
    rfl
  exact test.trans ⟨And.right,fun sub => ⟨N.subset_name ext a y sub,sub⟩⟩

end OpenTuring.SetTheory.Forcing
