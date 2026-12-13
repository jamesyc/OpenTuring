module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.GenericHull

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Elementary)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Forcing
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun a b : V => a ∈ b)

/-- The exact tail-interpolation property used at a finite condition.
It permits only a hit through the unchanged prefix. Both charts and
the prefix are allowed to depend on that condition. -/
@[expose] def PrefixInterpolation (A C D family chart : V) (tr : IsTransitive D) (cIn : C ∈ D) : Prop :=
  ∀ p ∈ freezingPoset A C family, ∃ (initial : Domain E D → Domain E D), Elementary (domainMem D) initial ∧
    initial ⟨C,cIn⟩ = ⟨C,cIn⟩ ∧ ∃ (head : Domain E C → Domain E C) (prior : Domain E C → Domain E D),
    Function.Surjective prior ∧
    (∀ b, (head b).val = (initial ⟨b.val,tr.transitive C cIn _ b.property⟩).val) ∧
    (∀ b, value chart (head b).val = (initial (prior b)).val) ∧
    (∀ x y, (⟨x,y⟩ₖ : V) ∈ p → ∃ u, (head u).val = y) ∧
    ∀ b : Domain E C, ∃ k ∈ family, p ⊆ k ∧ ∃ x ∈ A, value k x = (head b).val

theorem witnessRefinement_of_interpolation {A C D family chart : V} (tr : IsTransitive D) (cIn : C ∈ D)
    (functions : ∀ k ∈ family, k ∈ C ^ A) (chartFn : chart ∈ D ^ C) (input : PrefixInterpolation A C D family chart tr cIn) :
    WitnessRefinement A C family D chart := by
  intro n φ p hp x y frozen need
  obtain ⟨initial,elem,_,head,prior,onto,_,natural,covered,admits⟩ := input p hp
  let arg (i : Fin n) := (covered _ _ (frozen i)).choose
  have reads (i : Fin n) : value chart (y i) = (initial (prior (arg i))).val := by
    rw [← (covered _ _ (frozen i)).choose_spec]
    exact natural _
  obtain ⟨z,hz,hit⟩ := need
  let mapped := fun i => initial (prior (arg i))
  have env : (fun i => value chart (y i)) = Subtype.val ∘ mapped := funext reads
  rw [env] at hit
  have source := (query_iff φ mapped (⟨z,hz⟩ : Domain E D)).mp hit
  have needed : ∃ b : Domain E D, φ.eval (domainMem D) (Fin.cases b (initial ∘ (prior ∘ arg))) := ⟨_,source⟩
  obtain ⟨b,before⟩ := (elem (.ex φ) (prior ∘ arg)).mpr needed
  obtain ⟨a,rfl⟩ := onto b
  obtain ⟨k,hk,incl,t,ht,edge⟩ := admits a
  have kfn := functions k hk
  let result := value k t
  have e := function_value_entry kfn ht
  have next := freeze_entry kfn hk (mem_freezingPoset.mp hp).2.1 incl e
  have hy := (mem_of_mem_functions kfn e).2
  refine ⟨_,next,fun _ h => mem_insert.mpr (.inr h),t,ht,result,hy,mem_insert.mpr (.inl rfl),?_⟩
  rw [env]
  have value : value chart result = (initial (prior a)).val := (congrArg (value chart) edge).trans (natural a)
  rw [value]
  apply (query_iff φ mapped (initial (prior a))).mpr
  have eq : initial ∘ Fin.cases (motive := fun _ => Domain E D) (prior a) (prior ∘ arg) =
      Fin.cases (initial (prior a)) mapped := by funext i; exact Fin.cases rfl (fun _ => rfl) i
  exact eq ▸ (elem φ (Fin.cases (prior a) (prior ∘ arg))).mp before

/-- Three dense requests identify the generic chart's carrier slice. -/
@[expose] def CarrierRefinement (A C family chart : V) : Prop :=
  (∀ p ∈ freezingPoset A C family, ∃ q ∈ freezingPoset A C family, p ⊆ q ∧
    ∃ a ∈ A, ∃ b ∈ C, (⟨a,b⟩ₖ : V) ∈ q ∧ value chart b = C) ∧
  (∀ p ∈ freezingPoset A C family, ∀ x y, (⟨x,y⟩ₖ : V) ∈ p → ∃ q ∈ freezingPoset A C family, p ⊆ q ∧
    ∃ a ∈ A, ∃ b ∈ C, (⟨a,b⟩ₖ : V) ∈ q ∧ value chart b = y) ∧
  ∀ p ∈ freezingPoset A C family, ∀ x y, (⟨x,y⟩ₖ : V) ∈ p → value chart y ∈ C →
    ∃ q ∈ freezingPoset A C family, p ⊆ q ∧ ∃ a ∈ A, (⟨a,value chart y⟩ₖ : V) ∈ q

theorem carrierRefinement_of_interpolation {A C D family chart : V} (tr : IsTransitive D) (cIn : C ∈ D)
    (functions : ∀ k ∈ family, k ∈ C ^ A) (input : PrefixInterpolation A C D family chart tr cIn) :
    CarrierRefinement A C family chart := by
  have put {p : V} (hp : p ∈ freezingPoset A C family) (head : Domain E C → Domain E C)
      (admits : ∀ b, ∃ k ∈ family, p ⊆ k ∧ ∃ x ∈ A, value k x = (head b).val) (b : Domain E C) :
      ∃ q ∈ freezingPoset A C family, p ⊆ q ∧ ∃ a ∈ A, (⟨a,(head b).val⟩ₖ : V) ∈ q := by
    obtain ⟨k,hk,incl,a,ha,eq⟩ := admits b
    have e := function_value_entry (functions k hk) ha
    rw [eq] at e
    exact ⟨_,freeze_entry (functions k hk) hk (mem_freezingPoset.mp hp).2.1 incl e,
      fun _ h => mem_insert.mpr (.inr h),a,ha,mem_insert.mpr (.inl rfl)⟩
  constructor
  · intro p hp
    obtain ⟨j,_,fixed,head,prior,onto,_,law,_,admits⟩ := input p hp
    obtain ⟨b,hb⟩ := onto ⟨C,cIn⟩
    obtain ⟨q,hq,pq,a,ha,hit⟩ := put hp head admits b
    exact ⟨q,hq,pq,a,ha,(head b).val,(head b).property,hit,
      (law b).trans (congrArg Subtype.val ((congrArg j hb).trans fixed))⟩
  constructor
  · intro p hp x y xy
    obtain ⟨j,_,_,head,prior,onto,acts,law,has,admits⟩ := input p hp
    obtain ⟨v,hv⟩ := has x y xy
    obtain ⟨b,hb⟩ := onto ⟨v.val,tr.transitive C cIn _ v.property⟩
    obtain ⟨q,hq,pq,a,ha,hit⟩ := put hp head admits b
    exact ⟨q,hq,pq,a,ha,(head b).val,(head b).property,hit,
      (law b).trans ((congrArg (fun z : Domain E D => (j z).val) hb).trans ((acts v).symm.trans hv))⟩
  · intro p hp x y xy inC
    obtain ⟨j,elem,fixed,head,prior,_,acts,law,has,admits⟩ := input p hp
    obtain ⟨v,hv⟩ := has x y xy
    have name : value chart y = (j (prior v)).val := (congrArg (value chart) hv.symm).trans (law v)
    have before : (prior v).val ∈ C := (elem.mem_iff (prior v) ⟨C,cIn⟩).mpr (by
      rw [fixed]; exact (congrArg (fun u : V => u ∈ C) name).mp inC)
    let b : Domain E C := ⟨(prior v).val,before⟩
    obtain ⟨q,hq,pq,a,ha,hit⟩ := put hp head admits b
    have eq : (head b).val = value chart y := (acts b).trans name.symm
    exact ⟨q,hq,pq,a,ha,eq ▸ hit⟩

end OpenTuring.Theory.I0.Iteration.InverseReflection
