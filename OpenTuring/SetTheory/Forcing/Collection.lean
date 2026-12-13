module
public import OpenTuring.SetTheory.Forcing.NameComprehension
public import OpenTuring.SetTheory.Rank.FoundationCollection

public section
namespace OpenTuring.SetTheory.Forcing
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Rank (boundedCollection_of_zf)

variable {V M : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [SetStructure M]
variable {Q order : V} (N : NameModel Q order M)

theorem NameModel.full_name (B : V) (z : M) : z ∈ N.val (B ×ˢ Q) ↔ ∃ b ∈ B, N.val b = z := by
  rw [N.members]
  constructor
  · rintro ⟨b,p,entry,_,eq⟩
    have coords : b ∈ B ∧ p ∈ Q := by simpa [mem_prod_iff,kpair_iff] using entry
    exact ⟨b,coords.1,eq⟩
  · rintro ⟨b,hb,rfl⟩
    obtain ⟨p,hp⟩ := N.generic.inhabited
    exact ⟨b,p,mem_prod_iff.mpr ⟨b,hb,p,N.generic.condition _ hp,rfl⟩,hp,rfl⟩

/-- Bound possible forcing witnesses over the ground set dom(A) × Q.
Ordinary Collection in the ground supplies the bound even if the names
cannot be chosen by a ground-model choice function. -/
theorem NameModel.collect (A : V) {n : Nat} (φ : Formula (n+2)) (params : Fin n → V) :
    ∃ B : M, ∀ x ∈ N.val A, (∃ y : M, φ.eval (· ∈ ·) (y :> x :> N.val ∘ params)) →
      ∃ y ∈ B, φ.eval (· ∈ ·) (y :> x :> N.val ∘ params) := by
  let P (pair name : V) := N.language.Forces Q order (kpair.π₂ pair) φ (name :> kpair.π₁ pair :> params)
  have defined : ℒₛₑₜ-relation[V] P := by
    let args : Fin ((n+2)+3) → SetTheorySemiterm V 3 := &Q :> &order :> #0 :> #1 :> #2 :> fun i : Fin n => &(params i)
    let F (p b a : V) := N.language.Forces Q order p φ (b :> a :> params)
    letI : ℒₛₑₜ-relation₃[V] F := by
      refine ⟨(Rew.embSubsts args) ▹ N.language.translate φ,fun e => ?_⟩
      rw [Semiformula.eval_embSubsts]
      have env : Semiterm.val e id ∘ args = Q :> order :> e 0 :> e 1 :> e 2 :> params := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i => cases i using Fin.cases with
          | zero => rfl
          | succ i => cases i using Fin.cases with
            | zero => rfl
            | succ i => cases i using Fin.cases with
              | zero => rfl
              | succ i => cases i using Fin.cases <;> rfl
      rw [env]
      rfl
    exact DefinableRel₃.comp (P := F)
      (DefinableFunction₁.comp (F := kpair.π₂) (DefinableFunction.projection 0))
      (DefinableFunction.projection 1)
      (DefinableFunction₁.comp (F := kpair.π₁) (DefinableFunction.projection 0))
  obtain ⟨pool,contains⟩ := boundedCollection_of_zf P defined (domain A ×ˢ Q)
  refine ⟨N.val (pool ×ˢ Q),fun x hx found => ?_⟩
  obtain ⟨a,p,entry,_,rfl⟩ := (N.members x A).mp hx
  obtain ⟨y,hφ⟩ := found
  obtain ⟨b,rfl⟩ := N.onto y
  have args (z : V) : N.val ∘ (z :> a :> params) = N.val z :> N.val a :> N.val ∘ params := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  obtain ⟨q,hq,forced⟩ := (N.truth φ (b :> a :> params)).mp ((args b).symm ▸ hφ)
  let key : V := ⟨a,q⟩ₖ
  have member : key ∈ domain A ×ˢ Q := mem_prod_iff.mpr ⟨a,mem_domain_of_kpair_mem entry,q,N.generic.condition _ hq,rfl⟩
  have hit : P key b := by simpa only [P,key,kpair.π₁_kpair,kpair.π₂_kpair] using forced
  obtain ⟨c,hc,read⟩ := contains key member ⟨b,hit⟩
  have witness : N.language.Forces Q order q φ (c :> a :> params) := by
    simpa only [P,key,kpair.π₁_kpair,kpair.π₂_kpair] using read
  exact ⟨N.val c,(N.full_name pool _).mpr ⟨c,hc,rfl⟩,(args c) ▸ (N.truth φ _).mpr ⟨q,hq,witness⟩⟩

end OpenTuring.SetTheory.Forcing
