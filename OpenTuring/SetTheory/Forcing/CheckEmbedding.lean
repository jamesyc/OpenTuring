module
public import OpenTuring.SetTheory.MembershipEndEmbedding.Foundation
public import OpenTuring.SetTheory.Forcing.CheckNames
public import OpenTuring.SetTheory.Forcing.NameQuotient

@[expose] public section
namespace OpenTuring.SetTheory.Forcing
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {Q order one : V}
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
variable (G : GroundGeneric Q (Refines order)) (refl : ∀ p ∈ Q, Refines order p p)

def GenericExtension := Quotient (nameSetoid trans G refl)

instance : SetStructure (GenericExtension trans G refl) where
  mem x y := quotientMembership trans G refl y x

instance : Nonempty (GenericExtension trans G refl) := ⟨Quotient.mk _ (Classical.arbitrary V)⟩

theorem check_entry_iff (topIn : one ∈ Q) (x b v : V) :
    NameEntry Q (checkName one x) b v ↔ v = one ∧ ∃ y ∈ x, b = checkName one y := by
  change v ∈ Q ∧ (⟨b,v⟩ₖ : V) ∈ checkName one x ↔ _
  rw [checkName_entries]
  constructor
  · rintro ⟨_,y,hy,same⟩
    exact ⟨(kpair_iff.mp same).2,y,hy,(kpair_iff.mp same).1⟩
  · rintro ⟨rfl,y,hy,rfl⟩
    exact ⟨topIn,y,hy,rfl⟩

include refl in
theorem check_forced_equal (topIn : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one)
    (x y p : V) (inside : p ∈ Q) :
    ForcesEqual Q order p (checkName one x) (checkName one y) ↔ x = y := by
  refine ⟨?_, fun h => h ▸ force_equal_refl refl _ inside⟩
  let A (a : V) := ∀ b t : V, ForcesEqual Q order t (checkName one a) (checkName one b) → a = b
  have d : ℒₛₑₜ-predicate[V] A := by
    let := checkName_definable (V := V) one
    let R (a b t : V) := ForcesEqual Q order t a b
    let : ℒₛₑₜ-relation₃[V] R := force_rel Q order
    have premise : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => R (checkName one (v 2)) (checkName one (v 1)) (v 0)) :=
      DefinableRel₃.comp (P := R)
        (DefinableFunction₁.comp (F := checkName one) (DefinableFunction.projection 2))
        (DefinableFunction₁.comp (F := checkName one) (DefinableFunction.projection 1)) (DefinableFunction.projection 0)
    have conclusion : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => v 2 = v 1) :=
      DefinableRel.comp (P := Eq) (DefinableFunction.projection 2) (DefinableFunction.projection 1)
    exact Definable.all (R := fun v b => ∀ t, R (checkName one (v 0)) (checkName one b) t → v 0 = b)
      (Definable.all (R := fun v t => R (checkName one (v 1)) (checkName one (v 0)) t → v 1 = v 0)
        (premise.imp conclusion))
  suffices A x from this y p
  apply ground_induction A d _ x
  intro a ih b t eq
  obtain ⟨ht,forward,backward⟩ := equal_step eq
  apply mem_ext_iff.mpr
  intro z
  constructor
  · intro hz
    have here := (check_entry_iff topIn a (checkName one z) one).mpr ⟨rfl,z,hz,rfl⟩
    obtain ⟨u,hu,_,child,weight,entry,_,related⟩ := forward _ _ here t ht (refl t ht) (top t ht)
    obtain ⟨_,z',hz',rfl⟩ := (check_entry_iff topIn b child weight).mp entry
    exact (ih z hz z' u related).symm ▸ hz'
  · intro hz
    have here := (check_entry_iff topIn b (checkName one z) one).mpr ⟨rfl,z,hz,rfl⟩
    obtain ⟨u,hu,_,child,weight,entry,_,related⟩ := backward _ _ here t ht (refl t ht) (top t ht)
    obtain ⟨_,z',hz',rfl⟩ := (check_entry_iff topIn a child weight).mp entry
    exact (ih z' hz' z u related) ▸ hz'

noncomputable def check (one x : V) : GenericExtension trans G refl := Quotient.mk _ (checkName one x)

theorem check_injective (topIn : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one) :
    Function.Injective (check trans G refl one) := by
  intro x y eq
  obtain ⟨p,inG,forces⟩ := (nameSetoid_rel_iff trans G refl _ _).mp (Quotient.exact eq)
  exact (check_forced_equal refl topIn top x y p (G.condition p inG)).mp forces

/-- Every member of a ground set in the generic quotient is itself
a ground set, with the same original membership witness. -/
theorem mem_check_iff (topIn : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one)
    (z : GenericExtension trans G refl) (x : V) :
    z ∈ check trans G refl one x ↔ ∃ y ∈ x, z = check trans G refl one y := by
  induction z using Quotient.inductionOn with
  | _ a =>
    change quotientMembership trans G refl (Quotient.mk _ a) (Quotient.mk _ (checkName one x)) ↔ _
    rw [quotientMembership_mk, generic_member_entries trans G refl]
    constructor
    · rintro ⟨b,v,entry,_,same⟩
      obtain ⟨_,y,hy,rfl⟩ := (check_entry_iff topIn x b v).mp entry
      exact ⟨y,hy,Quotient.sound ((nameSetoid_rel_iff trans G refl _ _).mpr same)⟩
    · rintro ⟨y,hy,same⟩
      obtain ⟨p,hp⟩ := G.inhabited
      exact ⟨checkName one y,one,(check_entry_iff topIn _ _ _).mpr ⟨rfl,y,hy,rfl⟩,
        G.weakens hp topIn (top p (G.condition p hp)),(nameSetoid_rel_iff trans G refl _ _).mp (Quotient.exact same)⟩

noncomputable def checkEmbedding (topIn : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one) :
    MembershipEndEmbedding V (GenericExtension trans G refl) where
  toFun := check trans G refl one
  inj' := check_injective trans G refl topIn top
  mem_image := mem_check_iff trans G refl topIn top

end OpenTuring.SetTheory.Forcing
