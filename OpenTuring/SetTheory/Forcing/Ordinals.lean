module
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.SetTheory.Forcing.Extension
public import OpenTuring.SetTheory.Rank.FoundationCollection

public section

open OpenTuring.SetTheory.Rank (cumulativeLevel cumulativeLevel_covers cumulativeLevel_defined mem_cumulativeLevel)

open OpenTuring.SetTheory.Graphs (atDef)
namespace OpenTuring.SetTheory.Forcing
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Rank
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A uniform forcing bound is expressed using dense truth. Density can
be tested in the ground model even for externally ill-founded ranks. -/
@[expose] def DenseForces (Q order : V) {n : Nat} (φ : Formula n) (env : Fin n → V) : Prop :=
  ∀ p ∈ Q, ∃ q ∈ Q, Refines order q p ∧ nameLanguage.Forces Q order q φ env

def denseForcesDef {n : Nat} (φ : Formula n) : SetTheorySemisentence (n + 2) :=
  let translated := nameLanguage.translate φ
  “Q order. ∀ p ∈ Q, ∃ q ∈ Q, !atDef order q p ∧ !translated Q order q ⋯”

theorem denseForces_eval (Q order : V) {n : Nat} (φ : Formula n) (env : Fin n → V) :
    (denseForcesDef φ).Evalb (Q :> order :> env) ↔ DenseForces Q order φ env := by
  simp [denseForcesDef,DenseForces,AtomicLanguage.Forces,Refines,at_defines.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

variable {Q order one : V}
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
variable (refl : ∀ p ∈ Q, Refines order p p)

/-- In a countable ground, dense forcing agrees with truth in all
generic name quotients, by taking a generic filter through each condition. -/
theorem dense_iff_every_generic [Countable V] {n : Nat} (φ : Formula n) (env : Fin n → V) :
    DenseForces Q order φ env ↔ ∀ G : GroundGeneric Q (Refines order),
      φ.eval (quotientMembership trans G refl) (Quotient.mk (nameSetoid trans G refl) ∘ env) := by
  constructor
  · intro dense G
    obtain ⟨p,hp,forced⟩ := G.meets_predicate _ (forces_def nameLanguage φ env Q order) dense
    exact (name_quotient_truth trans G refl φ env).mpr ⟨p,hp,forced⟩
  · intro all p hp
    obtain ⟨G,gp⟩ := ground_generic_exists hp refl trans
    obtain ⟨q,gq,forced⟩ := (name_quotient_truth trans G refl φ env).mp (all G)
    obtain ⟨r,gr,rp,rq⟩ := G.directed gp gq
    exact ⟨r,G.condition r gr,rp,nameLanguage.monotone trans (name_language_monotone trans) φ env
      (G.condition q gq) (G.condition r gr) rq forced⟩

private def boundedOrdinalDef : SetTheorySemisentence 2 := “x a. !IsOrdinal.dfn x → x ∈ a”
def boundedOrdinal : Formula 2 := OpenTuring.FirstOrder.MembershipFragment.lower boundedOrdinalDef id Empty.elim

private theorem boundedOrdinal_eval {M : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (x a : M) :
    boundedOrdinal.eval (· ∈ ·) ![x,a] ↔ (IsOrdinal x → x ∈ a) := by
  have read : boundedOrdinal.eval (· ∈ ·) ![x,a] ↔ boundedOrdinalDef.Evalb ![x,a] := by
    simpa only [boundedOrdinal,Semiformula.Evalb.eq_1,Function.comp_id,Empty.eq_elim] using
      OpenTuring.FirstOrder.MembershipFragment.lower_eval (V := M) boundedOrdinalDef id Empty.elim ![x,a]
  exact read.trans (by simp [boundedOrdinalDef,IsOrdinal.defined.iff])

private theorem bound_definable (Q order one : V) : ℒₛₑₜ-relation[V]
    (fun a x => DenseForces Q order boundedOrdinal ![x,checkName one a]) := by
  have d : Defined (fun v : Fin 4 → V => DenseForces (v 0) (v 1) boundedOrdinal ![v 2,v 3]) (denseForcesDef boundedOrdinal) := by
    refine .mk fun v => ?_
    have same : v = ![v 0,v 1,v 2,v 3] := by
      funext i
      have cases : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
      rcases cases i with rfl | rfl | rfl | rfl <;> rfl
    conv_lhs => rw [same]
    exact denseForces_eval _ _ _ _
  have checkDef := checkName_definable one
  exact Definable.substitution d.to_definable
    (f := ![fun _ => Q,fun _ => order,fun e : Fin 2 → V => e 1,fun e => checkName one (e 0)]) (by
      intro i
      have cases : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
      rcases cases i with rfl | rfl | rfl | rfl
      · exact DefinableFunction.const Q
      · exact DefinableFunction.const order
      · exact DefinableFunction.projection 1
      · exact DefinableFunction₁.comp (F := checkName one) (DefinableFunction.projection 0))

variable (topIn : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one)
include trans refl topIn top in
/-- An ordinal named by an element of rank α lies below check α in
every generic extension. Both the induction and its predicate are in the
ground model; the metatheory never inducts on the name's members. -/
theorem ordinal_name_rank_bound [Countable V] (α : Ordinal V) {x : V} (hx : x ∈ cumulativeLevel (α : V)) :
    DenseForces Q order boundedOrdinal ![x,checkName one (α : V)] := by
  let good (a : V) := ∀ t ∈ cumulativeLevel a, DenseForces Q order boundedOrdinal ![t,checkName one a]
  have d : ℒₛₑₜ-predicate[V] good := by
    have level := cumulativeLevel_defined (V := V)
    have defined := bound_definable Q order one
    have inLevel : (ℒₛₑₜ).Definable (fun e : Fin 2 → V => e 0 ∈ cumulativeLevel (e 1)) := by definability
    exact Definable.all (R := fun e t => t ∈ cumulativeLevel (e 0) →
      DenseForces Q order boundedOrdinal ![t,checkName one (e 0)]) (inLevel.imp (defined.retraction ![1,0]))
  have all : ∀ i : Ordinal V, good i := by
    apply transfinite_induction good d
    intro i earlier t ht
    obtain ⟨b,bi,contains⟩ := (mem_cumulativeLevel i).mp ht
    let β := (i.ordinal.of_mem bi).toOrdinal
    apply (dense_iff_every_generic trans refl _ _).mpr
    intro G
    let M := GenericExtension trans G refl
    letI := generic_extension_zf trans G refl topIn top
    let val (t : V) : M := Quotient.mk _ t
    let j := checkEmbedding trans G refl topIn top
    let item := val t
    change boundedOrdinal.eval (· ∈ ·) ![item,check trans G refl one (i : V)]
    apply (boundedOrdinal_eval _ _).mpr
    intro ordinal
    have small : item ⊆ j.toEmbedding (β : V) := by
      intro z hz
      obtain ⟨u,p,entry,_,eq⟩ := ((genericNameModel trans G refl).members z t).mp hz
      have uIn : u ∈ cumulativeLevel (β : V) := (pair_components_in (OpenTuring.SetTheory.Rank.level_transitive β) (contains _ entry)).1
      have bound := (dense_iff_every_generic trans refl _ _).mp (earlier β bi u uIn) G
      have interprets : IsOrdinal (val u) → val u ∈ check trans G refl one (β : V) :=
        (boundedOrdinal_eval _ _).mp bound
      have same : val u = z := eq
      exact same ▸ interprets (same.symm ▸ ordinal.of_mem hz)
    letI : IsOrdinal item := ordinal
    letI : IsOrdinal (j.toEmbedding (β : V)) := j.map_ordinal (β : V) β.ordinal
    have before := (j.mem_iff (β : V) (i : V)).mpr bi
    rcases IsOrdinal.subset_iff.mp small with same | strict
    · exact same.symm ▸ before
    · exact (j.map_ordinal (i : V) i.ordinal).toIsTransitive.transitive _ before _ strict
  exact all α x hx

include topIn top in
/-- Set forcing adds no ordinals to the generic quotient of any
countable ZF ground. The old ordinal is an actual member of a ground
rank bound, also when the ground is externally ill-founded. -/
theorem generic_ordinal_is_ground [Countable V] (G : GroundGeneric Q (Refines order))
    (a : GenericExtension trans G refl) (ordinal : letI := generic_extension_zf trans G refl topIn top; IsOrdinal a) :
    ∃ α : Ordinal V, a = check trans G refl one (α : V) := by
  letI := generic_extension_zf trans G refl topIn top
  obtain ⟨x,rfl⟩ := (Quotient.mk_surjective : Function.Surjective (Quotient.mk (nameSetoid trans G refl))) a
  obtain ⟨β,inRank⟩ := cumulativeLevel_covers x
  have law := (dense_iff_every_generic trans refl _ _).mp (ordinal_name_rank_bound trans refl topIn top β inRank) G
  have upper := (boundedOrdinal_eval (M := GenericExtension trans G refl) (Quotient.mk (nameSetoid trans G refl) x)
    (check trans G refl one (β : V))).mp law ordinal
  obtain ⟨α,ha,same⟩ := (mem_check_iff trans G refl topIn top _ _).mp upper
  exact ⟨(β.ordinal.of_mem ha).toOrdinal,same⟩

end OpenTuring.SetTheory.Forcing
