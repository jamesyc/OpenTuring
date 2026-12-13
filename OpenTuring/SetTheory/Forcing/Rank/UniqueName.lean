module
public import OpenTuring.SetTheory.Rank.FoundationCollection
public import OpenTuring.SetTheory.Coding.FoundationOperations
public import OpenTuring.SetTheory.Forcing.Rank.Below
public import OpenTuring.SetTheory.Forcing.Extension
public import OpenTuring.SetTheory.Graphs.FunctionFamilies

public section

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.SetTheory
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem below_at {n : Nat} (φ : Formula (n+1)) (Q o : V) (v : Fin n → V) :
    ℒₛₑₜ-relation[V] (fun p a => ForcesBelow Q o p φ (a :> v)) := by
  let slots := (fun e : Fin 2 → V => e 1) :> fun i : Fin n => (fun _ : Fin 2 → V => v i)
  have ds : ∀ i, (ℒₛₑₜ).DefinableFunction (slots i) :=
    Fin.cases (DefinableFunction.projection 1) (fun i => DefinableFunction.const (v i))
  apply (definable_forcesBelow φ Q o (fun e : Fin 2 → V => e 0) slots (DefinableFunction.projection 0) ds).of_iff
  intro e
  have same : (fun i => slots i e) = (e 1 :> v) := by funext i; cases i using Fin.cases <;> rfl
  rw [same]

private theorem unique_name_entries (Q o pool : V) {W : V → V → Prop} (d : ℒₛₑₜ-relation[V] W) :
    ∃ s : V, ∀ a p : V, (⟨a,p⟩ₖ : V) ∈ s ↔ p ∈ Q ∧
      ∃ b ∈ pool, ∃ q ∈ Q, ∃ u ∈ Q, Refines o p q ∧ Refines o p u ∧ W q b ∧ (⟨a,u⟩ₖ : V) ∈ b := by
  let S := domain (⋃ˢ pool)
  let hit (a p : V) := ∃ b ∈ pool, ∃ q ∈ Q, ∃ u ∈ Q, Refines o p q ∧ Refines o p u ∧ W q b ∧ (⟨a,u⟩ₖ : V) ∈ b
  have encoded : ℒₛₑₜ-relation[V] hit := by unfold hit Refines; definability
  refine ⟨boundedRelationGraph S Q hit encoded,fun a p => boundedRelationGraph_reads.trans ?_⟩
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨_,b,hb,_,_,u,_,_,_,_,atB⟩ := h
  exact mem_domain_of_kpair_mem (mem_sUnion_iff.mpr ⟨b,hb,atB⟩)

variable {Q o : V}
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines o a b → Refines o b c → Refines o a c)
variable (refl : ∀ p ∈ Q, Refines o p p)

/-- A uniquely defined set in every initial extension has one ground name
that works in all of them. Collection bounds witnesses without choosing
a name separately for every condition. -/
theorem unique_name [Countable V] {n : Nat} (φ : Formula (n+1)) (v : Fin n → V)
    (unique : ∀ H : GroundGeneric Q (Refines o), let N := genericNameModel trans H refl
      ∃! y, φ.eval (· ∈ ·) (y :> N.val ∘ v)) :
    ∃ s : V, ∀ H : GroundGeneric Q (Refines o), let N := genericNameModel trans H refl
      φ.eval (· ∈ ·) (N.val s :> N.val ∘ v) := by
  let W (p a : V) := ForcesBelow Q o p φ (a :> v)
  have d : ℒₛₑₜ-relation[V] W := below_at φ Q o v
  obtain ⟨pool,bound⟩ := OpenTuring.SetTheory.Rank.boundedCollection_of_zf W d Q
  obtain ⟨s,reads⟩ := unique_name_entries Q o pool d
  refine ⟨s,fun H => ?_⟩
  let N := genericNameModel trans H refl
  have truth (b : V) : φ.eval (· ∈ ·) (N.val b :> N.val ∘ v) ↔ ∃ q, H.holds q ∧ W q b := by
    have same : N.val ∘ (b :> v) = (N.val b :> N.val ∘ v) := by funext i; cases i using Fin.cases <;> rfl
    exact same ▸ generic_below_truth trans refl H φ (b :> v)
  obtain ⟨y,hy,only⟩ := unique H
  obtain ⟨b,rfl⟩ := N.onto y
  obtain ⟨q,hq,wq⟩ := (truth b).mp hy
  obtain ⟨w,hw,ww⟩ := bound q (H.condition _ hq) ⟨b,wq⟩
  have yw := only (N.val w) ((truth w).mpr ⟨q,hq,ww⟩)
  have same : N.val s = N.val b := by
    apply generic_extension_extensional trans H refl
    intro z
    constructor
    · intro hz
      obtain ⟨a,p,entry,hp,rfl⟩ := (N.members z s).mp hz
      obtain ⟨_,c,_,r,hr,u,hu,pr,pu,wr,inC⟩ := (reads a p).mp entry
      have cy := only (N.val c) ((truth c).mpr ⟨r,H.weakens hp hr pr,wr⟩)
      exact cy ▸ (N.members (N.val a) c).mpr ⟨a,u,inC,H.weakens hp hu pu,rfl⟩
    · intro hz
      obtain ⟨a,u,inW,gu,rfl⟩ := (N.members z w).mp (yw.symm ▸ hz)
      obtain ⟨p,gp,pq,pu⟩ := H.directed hq gu
      exact (N.members (N.val a) s).mpr ⟨a,p,(reads a p).mpr
        ⟨H.condition _ gp,w,hw,q,H.condition _ hq,u,H.condition _ gu,pq,pu,ww,inW⟩,gp,rfl⟩
  change φ.eval (· ∈ ·) (N.val s :> N.val ∘ v)
  rw [same]
  exact hy

end OpenTuring.SetTheory.Forcing
