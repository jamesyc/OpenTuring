module
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.RankLanguage

@[expose] public section

open OpenTuring.SetTheory.Graphs (pair_components_in)


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion
namespace OpenTuring.SetTheory.Forcing.RankForcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {Q order S : V} (tr : IsTransitive S)
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
variable (G : GroundGeneric Q (Refines order)) (refl : ∀ p ∈ Q, Refines order p p)
local notation "M" => GenericExtension trans G refl
local notation "Pt" => Domain (fun a b : V => a ∈ b) S

noncomputable def poolValue (x : Pt) : Domain (fun a b : M => a ∈ b) ((genericNameModel trans G refl).val (S ×ˢ Q)) := ⟨(genericNameModel trans G refl).val x.val,((genericNameModel trans G refl).full_name S _).mpr ⟨x.val,x.property,rfl⟩⟩

theorem poolValue_surjective : Function.Surjective (poolValue (S := S) trans G refl) := by
  intro z
  obtain ⟨a,ha,same⟩ := ((genericNameModel trans G refl).full_name S z.val).mp z.property
  exact ⟨⟨a,ha⟩,Subtype.ext same⟩

include tr in
/-- Truth in the actual transitive set of values of pool names. A
stronger condition may choose a different representative as witness,
but every such name lies in the same bounded ground pool. -/
theorem pool_truth {n : Nat} (φ : Formula n) (v : Fin n → Pt) :
    φ.eval (domainMem ((genericNameModel trans G refl).val (S ×ˢ Q))) (poolValue trans G refl ∘ v) ↔
      ∃ p, G.holds p ∧ Holds S Q order p φ (Subtype.val ∘ v) := by
  have defR : ℒₛₑₜ-relation[V] (Refines order) := by unfold Refines; definability
  induction φ with
  | eq i j =>
    change (poolValue trans G refl (v i) = poolValue trans G refl (v j)) ↔ _
    rw [Subtype.ext_iff]
    exact (Quotient.eq.trans (nameSetoid_rel_iff trans G refl _ _)).trans
      (exists_congr fun p => and_congr_right fun _ => (holds_eq tr _ (fun k => (v k).property) i j).symm)
  | mem i j =>
    exact (quotientMembership_mk trans G refl _ _).trans
      (exists_congr fun p => and_congr_right fun _ => (holds_mem tr _ (fun k => (v k).property) i j).symm)
  | bot =>
    simp [Formula.eval,Holds,translate]
  | imp a b ia ib =>
    constructor
    · intro impl
      by_cases yes : a.eval (domainMem ((genericNameModel trans G refl).val (S ×ˢ Q))) (poolValue trans G refl ∘ v)
      · obtain ⟨p,hp,h⟩ := (ib v).mp (impl yes)
        exact ⟨p,hp,(holds_imp a b _).mpr fun q hq qp _ => holds_mono tr trans b _ (fun k => (v k).property) (G.condition _ hp) hq qp h⟩
      · obtain ⟨p,hp,dec⟩ := G.decides defR refl _ (holds_def S Q order a (Subtype.val ∘ v))
        rcases dec with forced | no
        · exact (yes ((ia v).mpr ⟨p,hp,forced⟩)).elim
        · exact ⟨p,hp,(holds_imp a b _).mpr fun q hq qp before => (no q hq qp before).elim⟩
    · rintro ⟨p,hp,impl⟩ yes
      obtain ⟨q,hq,h⟩ := (ia v).mp yes
      obtain ⟨r,hr,rp,rq⟩ := G.directed hp hq
      exact (ib v).mpr ⟨r,hr,(holds_imp a b _).mp impl r (G.condition _ hr) rp
        (holds_mono tr trans a _ (fun k => (v k).property) (G.condition _ hq) (G.condition _ hr) rq h)⟩
  | ex a ih =>
    have env (x : Pt) : poolValue trans G refl ∘ (x :> v) = Fin.cases (poolValue trans G refl x) (poolValue trans G refl ∘ v) := by
      funext i; cases i using Fin.cases <;> rfl
    constructor
    · rintro ⟨z,hz⟩
      obtain ⟨x,rfl⟩ := poolValue_surjective trans G refl z
      obtain ⟨p,hp,h⟩ := (ih (x :> v)).mp ((env x).symm ▸ hz)
      have raw : Holds S Q order p a (x.val :> Subtype.val ∘ v) := by simpa only [Matrix.comp_vecCons''] using h
      have inside (i : Fin _) : (x.val :> Subtype.val ∘ v) i ∈ S := Fin.cases x.property (fun k => (v k).property) i
      exact ⟨p,hp,(holds_ex a _).mpr fun q hq qp => ⟨q,hq,refl q hq,x.val,x.property,
        holds_mono tr trans a _ inside (G.condition _ hp) hq qp raw⟩⟩
    · rintro ⟨p,hp,h⟩
      obtain ⟨q,hq,x,hx,works⟩ := G.meets_below defR refl _ (witness_def S Q order a _) hp ((holds_ex a _).mp h) trans
      let t : Pt := ⟨x,hx⟩
      exact ⟨poolValue trans G refl t,env t ▸ (ih (t :> v)).mpr ⟨q,hq,
        by simpa only [Matrix.comp_vecCons''] using works⟩⟩

include tr in
theorem pool_transitive : IsTransitive ((genericNameModel trans G refl).val (S ×ˢ Q)) := by
  constructor
  intro x hx z hz
  obtain ⟨a,ha,rfl⟩ := ((genericNameModel trans G refl).full_name S x).mp hx
  obtain ⟨b,p,entry,_,rfl⟩ := ((genericNameModel trans G refl).members z a).mp hz
  exact ((genericNameModel trans G refl).full_name S _).mpr ⟨b,(OpenTuring.SetTheory.Graphs.pair_components_in tr (tr.transitive _ ha _ entry)).1,rfl⟩

end OpenTuring.SetTheory.Forcing.RankForcing
