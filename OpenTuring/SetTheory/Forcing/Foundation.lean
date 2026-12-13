module
public import OpenTuring.SetTheory.Forcing.NameComprehension
public import OpenTuring.SetTheory.Rank.FoundationCollection
public import OpenTuring.SetTheory.Rank.FoundationSemantics
import Mathlib.Tactic.FinCases

public section
namespace OpenTuring.SetTheory.Forcing
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_defines cumulativeLevel_covers mem_cumulativeLevel)
open OpenTuring.FirstOrder.MembershipFragment (Formula)
variable {V M : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [SetStructure M]

/-- Meet a dense set of conditions giving a witness with no lower-rank
competitor below that condition. The rank minimization takes place in
the ground model, whose ordinals may be externally ill-founded. -/
theorem GroundGeneric.least_witness {Q : V} {R : V → V → Prop} (G : GroundGeneric Q R)
    (defR : ℒₛₑₜ-relation[V] R) (refl : ∀ p ∈ Q, R p p)
    (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, R a b → R b c → R a c)
    (F : V → V → Prop) (defF : ℒₛₑₜ-relation[V] F)
    (monotone : ∀ p ∈ Q, ∀ q ∈ Q, R q p → ∀ x, F p x → F q x)
    {p a : V} (hp : G.holds p) (given : F p a) :
    ∃ q, G.holds q ∧ ∃ α : Ordinal V, ∃ v ∈ cumulativeLevel α.val, F q v ∧
      ∀ b ∈ α.val, ∀ r ∈ Q, R r q → ∀ z ∈ cumulativeLevel b, ¬F r z := by
  let has (q l : V) := ∃ r ∈ Q, R r q ∧ ∃ v ∈ cumulativeLevel l, F r v
  have defHas : ℒₛₑₜ-relation[V] has := by
    letI := (cumulativeLevel_defines (V := V)).to_definable
    unfold has
    definability
  let good (q : V) := ∃ l : V, IsOrdinal l ∧ (∃ v ∈ cumulativeLevel l, F q v) ∧ ∀ b ∈ l, ¬has q b
  have defGood : ℒₛₑₜ-predicate[V] good := by
    letI := (cumulativeLevel_defines (V := V)).to_definable
    unfold good
    definability
  have dense (q : V) (hq : q ∈ Q) (qp : R q p) : ∃ r ∈ Q, R r q ∧ good r := by
    obtain ⟨level,inLevel⟩ := cumulativeLevel_covers a
    have existsLevel : ∃ α : Ordinal V, has q α.val :=
      ⟨level,q,hq,refl q hq,a,inLevel,monotone p (G.condition _ hp) q hq qp a given⟩
    have fixedQ : ℒₛₑₜ-predicate[V] (has q) :=
      DefinableRel.comp (P := has) (DefinableFunction.const q) (DefinableFunction.projection 0)
    obtain ⟨α,found,least⟩ := exists_minimal (has q) fixedQ existsLevel
    obtain ⟨r,hr,rq,v,hv,fr⟩ := found
    refine ⟨r,hr,rq,α.val,α.ordinal,⟨v,hv,fr⟩,fun b hb before => ?_⟩
    obtain ⟨t,ht,tr,z,hz,fz⟩ := before
    let β : Ordinal V := ⟨b,α.ordinal.of_mem hb⟩
    exact not_lt_of_ge (least β ⟨t,ht,trans t ht r hr q hq tr rq,z,hz,fz⟩) (show β < α from hb)
  obtain ⟨q,hq,l,hl,⟨v,hv,hit⟩,least⟩ := G.meets_below defR refl good defGood hp dense trans
  exact ⟨q,hq,hl.toOrdinal,v,hv,hit,fun b hb r hr rq z hz fz => least b hb ⟨r,hr,rq,z,hz,fz⟩⟩

/-- Regularity in the quotient follows by minimizing the ranks of possible
forced witnesses, with the witnessing condition in the generic filter. -/
theorem NameModel.regularity {Q order : V} (N : NameModel Q order M)
    (refl : ∀ p ∈ Q, (⟨p,p⟩ₖ : V) ∈ order)
    (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, (⟨a,b⟩ₖ : V) ∈ order → (⟨b,c⟩ₖ : V) ∈ order → (⟨a,c⟩ₖ : V) ∈ order)
    (mono : ∀ p ∈ Q, ∀ q ∈ Q, (⟨q,p⟩ₖ : V) ∈ order → ∀ a b,
      N.language.Forces Q order p (.mem 0 1 : Formula 2) ![a,b] → N.language.Forces Q order q (.mem 0 1 : Formula 2) ![a,b])
    (x : M) (hx : ∃ y : M, y ∈ x) : ∃ y ∈ x, ∀ z ∈ x, z ∉ y := by
  obtain ⟨a,rfl⟩ := N.onto x
  let F (p b : V) := N.language.Forces Q order p (.mem 0 1 : Formula 2) ![b,a]
  have defF : ℒₛₑₜ-relation[V] F := by
    let slots : Fin 5 → SetTheorySemiterm V 2 := ![&Q,&order,#0,#1,&a]
    refine ⟨(Rew.embSubsts slots) ▹ N.language.translate (.mem 0 1 : Formula 2),fun e => ?_⟩
    rw [Semiformula.eval_embSubsts]
    have env : Semiterm.val e id ∘ slots = ![Q,order,e 0,e 1,a] := by funext i; fin_cases i <;> rfl
    rw [env]
    rfl
  have truth (b : V) : N.val b ∈ N.val a ↔ ∃ p, N.generic.holds p ∧ F p b := N.truth (.mem 0 1 : Formula 2) ![b,a]
  obtain ⟨y,member⟩ := hx
  obtain ⟨b,rfl⟩ := N.onto y
  obtain ⟨p,hp,first⟩ := (truth b).mp member
  obtain ⟨q,hq,α,v,hv,hit,least⟩ := N.generic.least_witness (R := fun r s : V => (⟨r,s⟩ₖ : V) ∈ order)
    (by definability) refl trans F defF (fun p hp q hq qp b => mono p hp q hq qp b a) hp first
  refine ⟨N.val v,(truth v).mpr ⟨q,hq,hit⟩,fun z inX inV => ?_⟩
  obtain ⟨u,s,entry,_,rfl⟩ := (N.members z v).mp inV
  obtain ⟨r,hr,forced⟩ := (truth u).mp inX
  obtain ⟨t,ht,tq,tr⟩ := N.generic.directed hq hr
  obtain ⟨l,hl,bound⟩ := (mem_cumulativeLevel α).mp hv
  have transitive := OpenTuring.SetTheory.Rank.level_transitive (α.ordinal.of_mem hl).toOrdinal
  have inL := bound _ entry
  have singletonIn := transitive.transitive _ inL ({u} : V) (by simp [kpair])
  have uIn := transitive.transitive _ singletonIn u (mem_singleton_iff.mpr rfl)
  exact least l hl t (N.generic.condition _ ht) tq u uIn
    (mono r (N.generic.condition _ hr) t (N.generic.condition _ ht) tr u a forced)

end OpenTuring.SetTheory.Forcing
