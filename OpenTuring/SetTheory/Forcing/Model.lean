module
public import OpenTuring.SetTheory.FoundationSchemas
public import OpenTuring.SetTheory.Forcing.Collection
public import OpenTuring.SetTheory.Forcing.Foundation

public section
namespace OpenTuring.SetTheory.Forcing
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.FirstOrder.MembershipFragment
variable {V M : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [SetStructure M] [Nonempty M]
variable {Q order : V} (N : NameModel Q order M)

private theorem unary_syntax (P : M → Prop) (defined : ℒₛₑₜ-predicate[M] P) :
    ∃ (k : Nat) (φ : Formula (k+1)) (args : Fin k → M), ∀ x, φ.eval (· ∈ ·) (Fin.cases x args) ↔ P x := by
  obtain ⟨σ,read⟩ := defined
  obtain ⟨k,φ,args,spec⟩ := with_parameters σ
  refine ⟨k,φ,args,fun x => ?_⟩
  have env : attach (![x] : Fin 1 → M) args = Fin.cases x args := by
    change attach (Fin.cases x ![]) args = _
    rw [attach_cons,attach_empty]
  simpa only [env,Matrix.cons_val_zero] using (spec ![x]).trans (read ![x])

private theorem binary_syntax (R : M → M → Prop) (defined : ℒₛₑₜ-relation[M] R) :
    ∃ (k : Nat) (φ : Formula (k+2)) (args : Fin k → M), ∀ y x, φ.eval (· ∈ ·) (y :> x :> args) ↔ R y x := by
  obtain ⟨σ,read⟩ := defined
  obtain ⟨k,φ,args,spec⟩ := with_parameters σ
  refine ⟨k,φ,args,fun y x => ?_⟩
  have env : attach (![y,x] : Fin 2 → M) args = y :> x :> args := by
    change attach (Fin.cases y (Fin.cases x ![])) args = _
    rw [attach_cons,attach_cons,attach_empty]
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases <;> rfl
  simpa only [env,Matrix.cons_val_zero,Matrix.cons_val_one] using (spec ![y,x]).trans (read ![y,x])

theorem NameModel.separate_bounded (B : V) (P : M → Prop) (defined : ℒₛₑₜ-predicate[M] P) :
    ∃ s : M, ∀ z, z ∈ s ↔ (∃ a ∈ B, N.val a = z) ∧ P z := by
  obtain ⟨n,φ,args,describes⟩ := unary_syntax P defined
  choose names images using (fun i => N.onto (args i))
  have same : N.val ∘ names = args := funext images
  obtain ⟨s,_,reads⟩ := N.comprehension_name B φ names
  exact ⟨N.val s,fun z => (reads z).trans (and_congr_right fun _ => same.symm ▸ describes z)⟩

include N in
theorem NameModel.separates (A : M) (P : M → Prop) (defined : ℒₛₑₜ-predicate[M] P) :
    ∃ s : M, ∀ z, z ∈ s ↔ z ∈ A ∧ P z := by
  obtain ⟨a,rfl⟩ := N.onto A
  have pred : ℒₛₑₜ-predicate[M] (fun z => z ∈ N.val a ∧ P z) := by definability
  obtain ⟨s,read⟩ := N.separate_bounded (domain a) _ pred
  refine ⟨s,fun z => (read z).trans ⟨And.right,fun h => ?_⟩⟩
  obtain ⟨b,p,entry,_,eq⟩ := (N.members z a).mp h.1
  exact ⟨⟨b,mem_domain_of_kpair_mem entry,eq⟩,h⟩

include N in
theorem NameModel.replaces (A : M) (R : M → M → Prop) (defined : ℒₛₑₜ-relation[M] R)
    (total : ∀ x, ∃! y, R x y) : ∃ s : M, ∀ z, z ∈ s ↔ ∃ x ∈ A, R x z := by
  obtain ⟨a,rfl⟩ := N.onto A
  obtain ⟨n,φ,args,sem⟩ := binary_syntax (fun y x => R x y) (defined.retraction ![1,0])
  choose names images using (fun i => N.onto (args i))
  have same : N.val ∘ names = args := funext images
  obtain ⟨B,bounds⟩ := N.collect a φ names
  have bounded : (ℒₛₑₜ).Definable (fun v : Fin 2 → M => v 0 ∈ N.val a) :=
    DefinableRel.comp (P := Membership.mem) (DefinableFunction.const (N.val a)) (DefinableFunction.projection 0)
  have pred : ℒₛₑₜ-predicate[M] (fun z => ∃ x ∈ N.val a, R x z) :=
    Definable.exs (R := fun v x => x ∈ N.val a ∧ R x (v 0)) (bounded.and defined)
  obtain ⟨s,read⟩ := N.separates B _ pred
  refine ⟨s,fun z => (read z).trans ⟨And.right,fun h => ?_⟩⟩
  obtain ⟨x,hx,rel⟩ := h
  have test (y : M) : φ.eval (· ∈ ·) (y :> x :> N.val ∘ names) ↔ R x y := by rw [same]; exact sem y x
  obtain ⟨y,hy,truth⟩ := bounds x hx ⟨z,(test z).mpr rel⟩
  exact ⟨(total x).unique ((test y).mp truth) rel ▸ hy,x,hx,rel⟩

include N in
theorem NameModel.union (x : M) : ∃ s : M, ∀ z, z ∈ s ↔ ∃ y ∈ x, z ∈ y := by
  obtain ⟨a,rfl⟩ := N.onto x
  have pred : ℒₛₑₜ-predicate[M] (fun z => ∃ y ∈ N.val a, z ∈ y) := by definability
  obtain ⟨s,read⟩ := N.separate_bounded (domain (⋃ˢ domain a)) _ pred
  refine ⟨s,fun z => (read z).trans ⟨And.right,fun h => ?_⟩⟩
  obtain ⟨y,hy,hz⟩ := h
  obtain ⟨b,p,entry,_,rfl⟩ := (N.members y a).mp hy
  obtain ⟨c,q,member,_,eq⟩ := (N.members z b).mp hz
  exact ⟨⟨c,mem_domain_of_kpair_mem (mem_sUnion_iff.mpr ⟨b,mem_domain_of_kpair_mem entry,member⟩),eq⟩,N.val b,hy,hz⟩

include N in
/-- The generic model satisfies ZF for its actual names. Check names
supply the inductive set and the atomic construction supplies extensionality. -/
theorem NameModel.models_zf (ext : ∀ x y : M, (∀ z : M, z ∈ x ↔ z ∈ y) → x = y)
    (refl : ∀ p ∈ Q, (⟨p,p⟩ₖ : V) ∈ order)
    (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, (⟨a,b⟩ₖ : V) ∈ order → (⟨b,c⟩ₖ : V) ∈ order → (⟨a,c⟩ₖ : V) ∈ order)
    (mono : ∀ p ∈ Q, ∀ q ∈ Q, (⟨q,p⟩ₖ : V) ∈ order → ∀ a b,
      N.language.Forces Q order p (.mem 0 1 : Formula 2) ![a,b] → N.language.Forces Q order q (.mem 0 1 : Formula 2) ![a,b])
    (infinite : M↓[ℒₛₑₜ] ⊧ “∃ I, (∀ e, !isEmpty e → e ∈ I) ∧ ∀ x ∈ I, ∀ y, !isSucc y x → y ∈ I”) : M↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  apply OpenTuring.SetTheory.models_zf_of_schemas _ N.separates N.replaces
  constructor
  intro σ ax
  cases ax with
  | equality _ h => exact Theory.models M (𝗘𝗤 ℒₛₑₜ) h
  | empty_set =>
    simp [models_iff,isEmpty]
    refine ⟨N.val ∅,fun z hit => ?_⟩
    obtain ⟨_,_,entry,_,_⟩ := (N.members z ∅).mp hit
    exact not_mem_empty entry
  | extensionality =>
    simp [models_iff]
    exact fun x y => ⟨by rintro rfl z; rfl,ext x y⟩
  | pairing =>
    simp [models_iff]
    intro x y
    obtain ⟨a,rfl⟩ := N.onto x
    obtain ⟨b,rfl⟩ := N.onto y
    refine ⟨N.val (({a,b} : V) ×ˢ Q),fun z => (N.full_name _ z).trans ?_⟩
    constructor
    · rintro ⟨t,ht,eq⟩
      rcases mem_insert.mp ht with h | h
      · exact .inl (eq.symm.trans (congrArg N.val h))
      · exact .inr (eq.symm.trans (congrArg N.val (mem_singleton_iff.mp h)))
    · rintro (rfl | rfl)
      · exact ⟨a,by simp,rfl⟩
      · exact ⟨b,by simp,rfl⟩
  | union => simpa [models_iff] using N.union
  | power_set => simpa [models_iff,isSubsetOf] using N.powerset ext
  | foundation =>
    simp [models_iff,isNonempty,Rew.q_subst,Matrix.comp_vecCons',Function.comp_def]
    exact fun a z hz => N.regularity refl trans mono a ⟨z,hz⟩
  | infinity => exact infinite

end OpenTuring.SetTheory.Forcing
