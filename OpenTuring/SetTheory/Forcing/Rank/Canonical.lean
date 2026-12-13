module
public import OpenTuring.FirstOrder.MembershipFragment
public import OpenTuring.SetTheory.Rank.CodedLevels
public import OpenTuring.SetTheory.Forcing.Rank.UniqueName

public section

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.Forcing
open OpenTuring.SetTheory
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevelDef cumulativeLevel_covers cumulativeLevel_defines)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def hasAtDef {n : Nat} (P : SetTheorySemisentence (n+1)) : SetTheorySemisentence (n+1) :=
  “α. ∃ D, !cumulativeLevelDef D α ∧ ∃ s ∈ D, !P s ⋯”

/-- Take the union of all candidates at their first cumulative rank.
This yields a single definition of the successor name, without picking
one representative by an ambient well-order. -/
def canonicalNameDef {n : Nat} (P : SetTheorySemisentence (n+1)) : SetTheorySemisentence (n+1) :=
  let has := hasAtDef P
  “z. ((∀ a, ¬!P a ⋯) ∧ !isEmpty z) ∨ ∃ α, !IsOrdinal.dfn α ∧ !has α ⋯ ∧
    (∀ β ∈ α, ¬!has β ⋯) ∧ ∃ D, !cumulativeLevelDef D α ∧
    ∀ y, y ∈ z ↔ ∃ a ∈ D, !P a ⋯ ∧ y ∈ a”

private def Candidate {n : Nat} (P : SetTheorySemisentence (n+1)) (v : Fin n → V) (s : V) := P.Evalb (s :> v)

private theorem canonical_eval {n : Nat} (P : SetTheorySemisentence (n+1)) (v : Fin n → V) (z : V) :
    (canonicalNameDef P).Evalb (z :> v) ↔
      ((∀ a, ¬Candidate P v a) ∧ z = ∅) ∨
      ∃ α : V, IsOrdinal α ∧ (∃ a ∈ cumulativeLevel α, Candidate P v a) ∧
        (∀ β ∈ α, ¬∃ a ∈ cumulativeLevel β, Candidate P v a) ∧
        ∀ y, y ∈ z ↔ ∃ a ∈ cumulativeLevel α, Candidate P v a ∧ y ∈ a := by
  have empty : Defined (fun a : Fin 1 → V => a 0 = ∅) isEmpty :=
    .mk fun a => by simpa [isEmpty,SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := a 0))
  have trim (A : V) (P : V → Prop) : (∀ x : V, ¬x = A ∨ ∀ y ∈ x, ¬P y) ↔ ∀ y ∈ A, ¬P y := by
    classical
    exact ⟨fun h => (h A).resolve_left (fun no => no rfl),
      fun h x => if eq : x = A then Or.inr (eq.symm ▸ h) else Or.inl eq⟩
  simp [canonicalNameDef,hasAtDef,Candidate,Semiformula.Evalb.eq_1,IsOrdinal.defined.iff,cumulativeLevel_defines.iff,
    empty.iff,Rew.q_subst,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const,trim]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem candidate_def {n : Nat} (P : SetTheorySemisentence (n+1)) (v : Fin n → V) :
    ℒₛₑₜ-predicate[V] (Candidate P v) := by
  let args : Fin (n+1) → SetTheorySemiterm V 1 := #0 :> fun i => &(v i)
  refine ⟨(Rew.embSubsts args) ▹ P,fun e => ?_⟩
  rw [Semiformula.eval_embSubsts]
  have env : Semiterm.val e id ∘ args = e 0 :> v := by funext i; cases i using Fin.cases <;> rfl
  rw [env]
  rfl

private theorem canonical_exists {n : Nat} (P : SetTheorySemisentence (n+1)) (v : Fin n → V) :
    ∃! z, (canonicalNameDef P).Evalb (z :> v) := by
  classical
  let has (α : V) := ∃ a ∈ cumulativeLevel α, Candidate P v a
  have cd := candidate_def P v
  have d : ℒₛₑₜ-predicate[V] has := by
    let := (cumulativeLevel_defines (V := V)).to_definable
    unfold has
    definability
  by_cases existsOne : ∃ a : V, Candidate P v a
  · obtain ⟨x,hx⟩ := existsOne
    obtain ⟨δ,dx⟩ := cumulativeLevel_covers x
    obtain ⟨α,hα,least⟩ := exists_minimal has d ⟨δ,x,dx,hx⟩
    let S := sep (cumulativeLevel α.val) (Candidate P v) cd
    have inside (y : V) : y ∈ ⋃ˢ S ↔ ∃ a ∈ cumulativeLevel α.val, Candidate P v a ∧ y ∈ a := by
      rw [mem_sUnion_iff]
      constructor
      · rintro ⟨a,ha,hy⟩
        exact ⟨a,(mem_sep_iff.mp ha).1,(mem_sep_iff.mp ha).2,hy⟩
      · rintro ⟨a,ha,good,hy⟩
        exact ⟨a,mem_sep_iff.mpr ⟨ha,good⟩,hy⟩
    refine ⟨⋃ˢ S,(canonical_eval P v _).mpr (.inr ⟨α.val,α.ordinal,hα,fun β hb yes =>
      (not_lt_of_ge (least (α.ordinal.of_mem hb).toOrdinal yes)) (show _ < α from hb),inside⟩),fun z hz => ?_⟩
    rcases (canonical_eval P v z).mp hz with none | ⟨β,ord,found,minimal,members⟩
    · exact (none.1 x hx).elim
    · have ab := least ord.toOrdinal found
      have ba : ord.toOrdinal ≤ α := le_of_not_gt fun lt => minimal α.val lt hα
      have same : β = α.val := congrArg Ordinal.val (le_antisymm ba ab)
      exact mem_ext_iff.mpr fun y => (members y).trans (same.symm ▸ (inside y).symm)
  · have missing (a : V) := fun (h : Candidate P v a) => existsOne ⟨a,h⟩
    refine ⟨∅,(canonical_eval P v _).mpr (.inl ⟨missing,rfl⟩),fun z hz => ?_⟩
    rcases (canonical_eval P v z).mp hz with ⟨_,eq⟩ | ⟨_,_,⟨a,_,h⟩,_⟩
    · exact eq
    · exact (missing a h).elim

noncomputable def canonicalName {n : Nat} (P : SetTheorySemisentence (n+1)) (v : Fin n → V) : V :=
  Classical.choose! (canonical_exists P v)

theorem canonicalName_iff {n : Nat} (P : SetTheorySemisentence (n+1)) (v : Fin n → V) (z : V) :
    z = canonicalName P v ↔ (canonicalNameDef P).Evalb (z :> v) :=
  Classical.choose!_eq_iff_right (canonical_exists P v)

def worksDef {n : Nat} (φ : Formula (n+1)) : SetTheorySemisentence (n+3) :=
  let below := forcesBelowDef φ
  “s Q o. ∀ p ∈ Q, !below Q o p s ⋯”

private theorem works_eval {n : Nat} (φ : Formula (n+1)) (Q o s : V) (v : Fin n → V) :
    Candidate (worksDef φ) (Q :> o :> v) s ↔ ∀ p ∈ Q, ForcesBelow Q o p φ (s :> v) := by
  have sem : Candidate (worksDef φ) (Q :> o :> v) s ↔
      ∀ p ∈ Q, (forcesBelowDef φ).Evalb (Q :> o :> p :> s :> v) := by
    simp [Candidate,worksDef,Semiformula.Evalb.eq_1,Matrix.comp_vecCons',Function.comp_def]
  exact sem.trans (forall_congr' fun p => imp_congr_right fun _ => forcesBelow_eval φ Q o p (s :> v))

/-- A candidate within a rank bounds the canonical union by that same rank. -/
theorem canonicalName_subset_level {n : Nat} (P : SetTheorySemisentence (n+1)) (v : Fin n → V)
    (β : Ordinal V) {w : V} (hw : w ∈ cumulativeLevel β.val) (works : P.Evalb (w :> v)) :
    canonicalName P v ⊆ cumulativeLevel β.val := by
  have spec := (canonical_eval P v _).mp ((canonicalName_iff P v _).mp rfl)
  rcases spec with ⟨none,_⟩ | ⟨α,ord,_,least,entry⟩
  · exact (none w works).elim
  have le : ord.toOrdinal ≤ β := le_of_not_gt fun h => least β.val h ⟨w,hw,works⟩
  intro y hy
  obtain ⟨a,ha,_,inA⟩ := (entry y).mp hy
  exact (OpenTuring.SetTheory.Rank.level_transitive β).transitive _ (OpenTuring.SetTheory.Rank.cumulativeLevel_mono le _ ha) _ inA

/-- The canonical union uses exactly the candidates in the first rank
in which one exists. -/
theorem canonicalName_witness {n : Nat} (P : SetTheorySemisentence (n+1)) (v : Fin n → V)
    (found : ∃ a, P.Evalb (a :> v)) :
    ∃ β : Ordinal V, (∃ a ∈ cumulativeLevel β.val, P.Evalb (a :> v)) ∧
      (∀ γ ∈ β.val, ¬∃ a ∈ cumulativeLevel γ, P.Evalb (a :> v)) ∧
      ∀ y, y ∈ canonicalName P v ↔ ∃ a ∈ cumulativeLevel β.val, P.Evalb (a :> v) ∧ y ∈ a := by
  rcases (canonical_eval P v _).mp ((canonicalName_iff P v _).mp rfl) with no | ⟨β,ord,atβ,least,read⟩
  · obtain ⟨a,ha⟩ := found
    exact (no.1 a ha).elim
  · exact ⟨ord.toOrdinal,atβ,least,read⟩

theorem works_iff_generics [Countable V] {Q o : V}
    (tr : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines o a b → Refines o b c → Refines o a c)
    (re : ∀ p ∈ Q, Refines o p p) {n : Nat} (φ : Formula (n+1)) (v : Fin n → V) (s : V) :
    (worksDef φ).Evalb (s :> Q :> o :> v) ↔
      ∀ H : GroundGeneric Q (Refines o), let N := genericNameModel tr H re
        φ.eval (· ∈ ·) (N.val s :> N.val ∘ v) := by
  have slots (H : GroundGeneric Q (Refines o)) :
      (genericNameModel tr H re).val ∘ (s :> v) =
        (genericNameModel tr H re).val s :> (genericNameModel tr H re).val ∘ v := by
    funext i
    cases i using Fin.cases <;> rfl
  apply (works_eval φ Q o s v).trans
  constructor
  · intro all H
    obtain ⟨p,hp⟩ := H.inhabited
    change φ.eval (· ∈ ·) ((genericNameModel tr H re).val s :> (genericNameModel tr H re).val ∘ v)
    rw [← slots H]
    exact (below_iff_every_generic tr re (H.condition _ hp) φ (s :> v)).mp (all p (H.condition _ hp)) H hp
  · intro all p hp
    apply (below_iff_every_generic tr re hp φ (s :> v)).mpr
    intro H _
    exact (slots H).symm ▸ all H

/-- A name that works uniformly for the intended value witnesses the
least-rank search in the ground. -/
theorem works_of_generics [Countable V] {Q o : V}
    (tr : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines o a b → Refines o b c → Refines o a c)
    (re : ∀ p ∈ Q, Refines o p p) {n : Nat} (φ : Formula (n+1)) (v : Fin n → V) (s : V)
    (correct : ∀ H : GroundGeneric Q (Refines o), let N := genericNameModel tr H re
      φ.eval (· ∈ ·) (N.val s :> N.val ∘ v)) :
    (worksDef φ).Evalb (s :> Q :> o :> v) :=
  (works_iff_generics tr re φ v s).mpr correct

variable {Q o : V}
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines o a b → Refines o b c → Refines o a c)
variable (refl : ∀ p ∈ Q, Refines o p p)

/-- The least-rank construction canonically names a uniquely specified
set in every generic, so it can serve as an internal recursion step. -/
theorem canonical_unique_name [Countable V] {n : Nat} (φ : Formula (n+1)) (v : Fin n → V)
    (unique : ∀ H : GroundGeneric Q (Refines o), let N := genericNameModel trans H refl
      ∃! y, φ.eval (· ∈ ·) (y :> N.val ∘ v)) (H : GroundGeneric Q (Refines o)) :
    let N := genericNameModel trans H refl
    φ.eval (· ∈ ·) (N.val (canonicalName (worksDef φ) (Q :> o :> v)) :> N.val ∘ v) := by
  let P := worksDef φ
  let args := Q :> o :> v
  let a := canonicalName P args
  let good := Candidate P args
  have correct (s : V) : good s ↔ ∀ K : GroundGeneric Q (Refines o), let N := genericNameModel trans K refl
      φ.eval (· ∈ ·) (N.val s :> N.val ∘ v) :=
    works_iff_generics trans refl φ v s
  obtain ⟨w,hw⟩ := unique_name trans refl φ v unique
  have spec := (canonical_eval P args a).mp ((canonicalName_iff P args a).mp rfl)
  obtain none | ⟨α,_,⟨b,hb,works⟩,_,union⟩ := spec
  · exact (none.1 w ((correct w).mpr hw)).elim
  let N := genericNameModel trans H refl
  have bGood := (correct b).mp works H
  have same : N.val a = N.val b := by
    apply generic_extension_extensional trans H refl
    intro z
    constructor
    · intro hz
      obtain ⟨x,p,entry,hp,rfl⟩ := (N.members z a).mp hz
      obtain ⟨s,_,hs,member⟩ := (union _).mp entry
      have eq := (unique H).unique ((correct s).mp hs H) bGood
      exact eq ▸ (N.members (N.val x) s).mpr ⟨x,p,member,hp,rfl⟩
    · intro hz
      obtain ⟨x,p,entry,hp,rfl⟩ := (N.members z b).mp hz
      exact (N.members _ a).mpr ⟨x,p,(union _).mpr ⟨b,hb,works,entry⟩,hp,rfl⟩
  change φ.eval (· ∈ ·) (N.val a :> N.val ∘ v)
  rw [same]
  exact bGood

end OpenTuring.SetTheory.Forcing
