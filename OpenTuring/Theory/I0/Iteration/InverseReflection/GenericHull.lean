module
public import OpenTuring.SetTheory.Coding.ElementarySets
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Freezing
public import OpenTuring.FirstOrder.MembershipFragment

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.FirstOrder.MembershipFragment OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Forcing
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The truth test for a fixed formula and fixed remaining parameters
is a ground-definable predicate of the potential first argument. -/
def stageQuery {n : Nat} (φ : Formula (n+1)) (S : V) (args : Fin n → V) (y : V) : Prop :=
  (toFormula φ.restrictTo).Evalb (Fin.snoc (Fin.cases y args) S)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem query_definable {n : Nat} (φ : Formula (n+1)) (S : V) (args : Fin n → V) :
    ℒₛₑₜ-predicate[V] (stageQuery φ S args) := by
  let slots : Fin ((n+1)+1) → SetTheorySemiterm V 1 := Fin.snoc (Fin.cases #0 (fun i => &(args i))) (&S)
  refine ⟨(Rew.embSubsts slots) ▹ (toFormula φ.restrictTo),fun v => ?_⟩
  rw [Semiformula.eval_embSubsts]
  have eq : Semiterm.val v id ∘ slots = Fin.snoc (Fin.cases (v 0) args) S := by
    funext i
    induction i using Fin.lastCases with
    | last => simp [slots]
    | cast i =>
      simp only [Function.comp_apply,slots,Fin.snoc_castSucc]
      cases i using Fin.cases <;> rfl
  rw [eq]
  exact Iff.rfl

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem query_iff {S : V} {n : Nat} (φ : Formula (n+1)) (args : Fin n → Domain (fun a b : V => a ∈ b) S)
    (y : Domain (fun a b : V => a ∈ b) S) :
    stageQuery φ S (Subtype.val ∘ args) y.val ↔ φ.eval (domainMem S) (Fin.cases y args) := by
  let v := Fin.cases (motive := fun _ => Domain (fun a b : V => a ∈ b) S) y args
  have env : Fin.cases y.val (Subtype.val ∘ args) = Subtype.val ∘ v := by funext i; exact Fin.cases rfl (fun _ => rfl) i
  unfold stageQuery
  rw [env,toFormula_eval]
  exact φ.eval_restrictTo (· ∈ ·) S v

/-- Ground witness refinement for the freezing comparison. A condition
which already fixes the parameters can be extended to capture one
existential witness through the chart. -/
@[expose] def WitnessRefinement (A C E D chart : V) : Prop :=
  ∀ {n : Nat} (φ : Formula (n+1)) (p : V), p ∈ freezingPoset A C E →
    ∀ x y : Fin n → V, (∀ i, (⟨x i,y i⟩ₖ : V) ∈ p) →
      (∃ z ∈ D, stageQuery φ D (fun i => value chart (y i)) z) →
      ∃ q ∈ freezingPoset A C E, p ⊆ q ∧
        ∃ a ∈ A, ∃ b ∈ C, (⟨a,b⟩ₖ : V) ∈ q ∧ stageQuery φ D (fun i => value chart (y i)) (value chart b)

section Generic
variable {A C E D chart : V}
variable (G : GroundGeneric (freezingPoset A C E) (Refines (extensionOrder (freezingPoset A C E))))

private theorem together {n : Nat} (x y : Fin n → V)
    (seen : ∀ i, ∃ p, G.holds p ∧ (⟨x i,y i⟩ₖ : V) ∈ p) :
    ∃ p, G.holds p ∧ ∀ i, (⟨x i,y i⟩ₖ : V) ∈ p := by
  induction n with
  | zero => obtain ⟨p,hp⟩ := G.inhabited; exact ⟨p,hp,fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨p,hp,rest⟩ := ih (fun i => x i.succ) (fun i => y i.succ) (fun i => seen i.succ)
    obtain ⟨q,hq,first⟩ := seen 0
    obtain ⟨t,ht,tp,tq⟩ := G.directed hp hq
    exact ⟨t,ht,fun i => Fin.cases ((extensionOrder_iff.mp tq).2.2 _ first) (fun k => (extensionOrder_iff.mp tp).2.2 _ (rest k)) i⟩

/-- Every finite existential witness requirement is met by the ground
generic filter. Only the particular ground formula being tested enters
the dense subset; no generic choice axiom or formula enumeration is used. -/
theorem generic_witness_captured (refines : WitnessRefinement A C E D chart)
    {n : Nat} (φ : Formula (n+1)) (x y : Fin n → V)
    (seen : ∀ i, ∃ p, G.holds p ∧ (⟨x i,y i⟩ₖ : V) ∈ p)
    (existsWitness : ∃ z ∈ D, stageQuery φ D (fun i => value chart (y i)) z) :
    ∃ a ∈ A, ∃ b ∈ C, (∃ p, G.holds p ∧ (⟨a,b⟩ₖ : V) ∈ p) ∧ stageQuery φ D (fun i => value chart (y i)) (value chart b) := by
  obtain ⟨p,hp,inputs⟩ := together G x y seen
  let win := stageQuery φ D (fun i => value chart (y i))
  let found (q : V) := ∃ a ∈ A, ∃ b ∈ C, (⟨a,b⟩ₖ : V) ∈ q ∧ win (value chart b)
  have defined : ℒₛₑₜ-predicate[V] found := by
    have d : ℒₛₑₜ-predicate[V] win := query_definable _ _ _
    unfold found
    definability
  have below (q : V) (hq : q ∈ (freezingPoset A C E)) (qp : Refines (extensionOrder (freezingPoset A C E)) q p) : ∃ r ∈ (freezingPoset A C E), Refines (extensionOrder (freezingPoset A C E)) r q ∧ found r := by
    obtain ⟨r,hr,sub,h⟩ := refines φ q hq x y (fun i => (extensionOrder_iff.mp qp).2.2 _ (inputs i)) existsWitness
    exact ⟨r,hr,extensionOrder_iff.mpr ⟨hr,hq,sub⟩,h⟩
  obtain ⟨r,hr,a,ha,b,hb,entry,truth⟩ := G.meets_below (by unfold Refines; definability) (extensionOrder_refl (freezingPoset A C E)) found defined hp below (extensionOrder_trans (freezingPoset A C E))
  exact ⟨a,ha,b,hb,⟨r,hr,entry⟩,truth⟩

/-- The stable chart-image range is an elementary substructure of the
target stage. It is enough that its external values agree with the
generic set graph, whose existence is proved by generic_freezing_graph. -/
theorem freezing_range_elementary (chartFn : chart ∈ D ^ C) (refines : WitnessRefinement A C E D chart)
    (f : Domain (fun a b : V => a ∈ b) A → Domain (fun a b : V => a ∈ b) C)
    (records : ∀ a b, f a = b ↔ ∃ p, G.holds p ∧ (⟨a.val,b.val⟩ₖ : V) ∈ p) :
    let point (a : Domain (fun x y : V => x ∈ y) A) : Domain (fun x y : V => x ∈ y) D :=
      ⟨value chart (f a).val,(mem_of_mem_functions chartFn (function_value_entry chartFn (f a).property)).2⟩
    let H := Set.range point
    ∀ {n : Nat} (φ : Formula n) (v : Fin n → H),
      φ.eval (fun a b : H => a.val.val ∈ b.val.val) v ↔ φ.eval (domainMem D) (Subtype.val ∘ v) := by
  let DomainAt := Domain (fun x y : V => x ∈ y)
  let point (a : DomainAt A) : DomainAt D := ⟨value chart (f a).val,(mem_of_mem_functions chartFn (function_value_entry chartFn (f a).property)).2⟩
  let H := Set.range point
  have witness {n : Nat} (φ : Formula (n+1)) (v : Fin n → H) (need : ∃ z : DomainAt D, φ.eval (domainMem D) (Fin.cases z (Subtype.val ∘ v))) :
      ∃ z : H, φ.eval (domainMem D) (Fin.cases z.val (Subtype.val ∘ v)) := by
    let labels (i : Fin n) := (v i).property.choose
    have identify (i : Fin n) : point (labels i) = (v i).val := (v i).property.choose_spec
    have env : (fun i => value chart (f (labels i)).val) = Subtype.val ∘ (Subtype.val ∘ v) :=
      funext fun i => congrArg Subtype.val (identify i)
    obtain ⟨z,hz⟩ := need
    have q := (query_iff φ (Subtype.val ∘ v) z).mpr hz
    rw [← env] at q
    obtain ⟨a,ha,b,hb,event,ok⟩ := generic_witness_captured G refines φ (fun i => (labels i).val) (fun i => (f (labels i)).val)
      (fun i => (records (labels i) _).mp rfl) ⟨z.val,z.property,q⟩
    let u : DomainAt A := ⟨a,ha⟩
    let b' : DomainAt C := ⟨b,hb⟩
    have eq := (records u b').mpr event
    have image : (point u).val = value chart b := congrArg (fun t : DomainAt C => value chart t.val) eq
    rw [env,← image] at ok
    exact ⟨⟨point u,u,rfl⟩,(query_iff φ (Subtype.val ∘ v) (point u)).mp ok⟩
  change ∀ {n : Nat} (φ : Formula n) (v : Fin n → H), φ.eval (fun a b : H => a.val.val ∈ b.val.val) v ↔ φ.eval (domainMem D) (Subtype.val ∘ v)
  intro n φ v
  induction φ with
  | mem => rfl
  | eq => exact Subtype.ext_iff
  | bot => rfl
  | imp _ _ h k => exact (h v).imp (k v)
  | ex φ ih =>
    change (∃ z : H, φ.eval (fun a b : H => a.val.val ∈ b.val.val) (Fin.cases z v)) ↔
      ∃ z : DomainAt D, φ.eval (domainMem D) (Fin.cases z (Subtype.val ∘ v))
    have step (z : H) : φ.eval (fun a b : H => a.val.val ∈ b.val.val) (Fin.cases z v) ↔
        φ.eval (domainMem D) (Fin.cases z.val (Subtype.val ∘ v)) := by
      have eq : Subtype.val ∘ (Fin.cases (motive := fun _ => H) z v) = Fin.cases z.val (Subtype.val ∘ v) := by
        funext i; exact Fin.cases rfl (fun _ => rfl) i
      exact (ih (Fin.cases z v)).trans (Iff.of_eq (congrArg (φ.eval (domainMem D)) eq))
    exact ⟨fun ⟨z,ok⟩ => ⟨z.val,(step z).mp ok⟩,fun need => by obtain ⟨z,ok⟩ := witness φ v need; exact ⟨z,(step z).mpr ok⟩⟩

end Generic
end OpenTuring.Theory.I0.Iteration.InverseReflection
