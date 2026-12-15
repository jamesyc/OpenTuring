module
public import OpenTuring.Arithmetic.ProofInduction

/-! # Restrictions on actual internally coded derivations

A finite, internally coded set contains a proof and all its immediate premises.
Every member passes the existing Foundation proof rule checker and a client
predicate. This representation supports restrictions such as a cut-degree
bound without replacing the underlying derivation calculus.
-/
@[expose] public section

namespace OpenTuring.FirstOrder.InternalProof

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]
variable (T : Theory L) [T.Δ₁]

/-- Every node belongs to the given restriction, and all its premises are in
this same internally finite set. -/
def Closed (allow : V → Prop) (nodes : V) : Prop :=
  ∀ d ∈ nodes, Derivation.Phi T {x | x ∈ nodes} d ∧ allow d

/-- An actual finite derivation whose every node satisfies `allow`. -/
def Restricted (allow : V → Prop) (d : V) : Prop :=
  ∃ nodes, d ∈ nodes ∧ Closed T allow nodes

private instance phi_defined : 𝚫ᴬ₁-Relation (fun d nodes : V =>
    Derivation.Phi T {x | x ∈ nodes} d) :=
  (Derivation.Phi_definable T).to_definable

private instance phi_sigma : 𝚺ᴬ₁-Relation (fun d nodes : V =>
    Derivation.Phi T {x | x ∈ nodes} d) := .of_deltaOne (phi_defined T)

variable {T}

namespace Closed

@[simp] theorem empty (allow : V → Prop) : Closed T allow (∅ : V) := by
  intro d hd
  simp at hd

theorem mono {allow other : V → Prop} {nodes : V}
    (h : Closed T allow nodes) (weaken : ∀ d, allow d → other d) :
    Closed T other nodes := by
  intro d hd
  exact ⟨(h d hd).1, weaken d (h d hd).2⟩

theorem union {allow : V → Prop} {left right : V}
    (hl : Closed T allow left) (hr : Closed T allow right) :
    Closed T allow (left ∪ right) := by
  intro d hd
  rcases mem_cup_iff.mp hd with hd | hd
  · exact ⟨(Derivation.construction T).monotone (v := ![])
      (fun x hx => mem_cup_iff.mpr (Or.inl hx)) (hl d hd).1, (hl d hd).2⟩
  · exact ⟨(Derivation.construction T).monotone (v := ![])
      (fun x hx => mem_cup_iff.mpr (Or.inr hx)) (hr d hd).1, (hr d hd).2⟩

theorem insert {allow : V → Prop} {nodes d : V}
    (h : Closed T allow nodes) (rule : Derivation.Phi T {x | x ∈ nodes} d)
    (permitted : allow d) : Closed T allow (insert d nodes) := by
  intro e he
  rcases mem_bitInsert_iff.mp he with rfl | he
  · exact ⟨(Derivation.construction T).monotone (v := ![])
      (fun x hx => mem_bitInsert_iff.mpr (Or.inr hx)) rule, permitted⟩
  · exact ⟨(Derivation.construction T).monotone (v := ![])
      (fun x hx => mem_bitInsert_iff.mpr (Or.inr hx)) (h e he).1, (h e he).2⟩

end Closed

theorem closed_defined {allow : V → Prop} (defined : ℒₒᵣ-predicate allow) :
    ℒₒᵣ-predicate (Closed T allow) := by
  let := defined
  unfold Closed
  apply Language.Definable.all
  apply Language.Definable.imp
  · definability
  · apply Language.Definable.and
    · exact Language.DefinableRel.comp
        (P := fun d nodes : V => Derivation.Phi T {x | x ∈ nodes} d)
        (Language.DefinableFunction.projection 0)
        (Language.DefinableFunction.projection 1)
    · exact Language.DefinablePred.comp (P := allow)
        (Language.DefinableFunction.projection 0)

theorem restricted_defined {allow : V → Prop} (defined : ℒₒᵣ-predicate allow) :
    ℒₒᵣ-predicate (Restricted T allow) := by
  let := closed_defined (T := T) defined
  unfold Restricted
  definability

/-- Uniform definability when a restriction also has an internal parameter. -/
theorem restricted_relation_defined {allow : V → V → Prop}
    (defined : ℒₒᵣ-relation allow) :
    ℒₒᵣ-relation (fun parameter d => Restricted T (allow parameter) d) := by
  let := defined
  unfold Restricted Closed
  apply Language.Definable.exs
  apply Language.Definable.and
  · definability
  · apply Language.Definable.all
    apply Language.Definable.imp
    · definability
    · apply Language.Definable.and
      · exact Language.DefinableRel.comp
          (P := fun d nodes : V => Derivation.Phi T {x | x ∈ nodes} d)
          (Language.DefinableFunction.projection 0)
          (Language.DefinableFunction.projection 1)
      · exact Language.DefinableRel.comp (P := allow)
          (Language.DefinableFunction.projection 2)
          (Language.DefinableFunction.projection 0)

set_option maxHeartbeats 800000 in
/-- The existing local rule checker remains definable when premise membership
is supplied by any definable binary relation. -/
theorem phi_relation_defined {premise : V → V → Prop}
    (defined : ℒₒᵣ-relation premise) :
    ℒₒᵣ-relation (fun parameter d => Derivation.Phi T {x | premise parameter x} d) := by
  let := defined
  unfold Derivation.Phi Bootstrapping.axL Bootstrapping.verumIntro
    Bootstrapping.andIntro Bootstrapping.orIntro Bootstrapping.allIntro Bootstrapping.exsIntro
    Bootstrapping.wkRule Bootstrapping.shiftRule Bootstrapping.cutRule Bootstrapping.axm
  simp only [Set.mem_ofPred_eq]
  apply Language.Definable.and
  · definability
  · repeat' apply Language.Definable.or
    all_goals repeat' (first | apply Language.Definable.exs | apply Language.Definable.and)
    all_goals definability

namespace Restricted

theorem allowed {allow : V → Prop} {d : V} (h : Restricted T allow d) : allow d := by
  obtain ⟨nodes, hd, closed⟩ := h
  exact (closed d hd).2

theorem mono {allow other : V → Prop} {d : V}
    (h : Restricted T allow d) (weaken : ∀ x, allow x → other x) :
    Restricted T other d := by
  obtain ⟨nodes, hd, closed⟩ := h
  exact ⟨nodes, hd, closed.mono weaken⟩

/-- A closed node set really consists of Foundation derivations. Strict descent
of premise codes rules out cycles, including in nonstandard arithmetic models. -/
theorem derivation {allow : V → Prop} {d : V} (h : Restricted T allow d) :
    Derivation T d := by
  obtain ⟨nodes, hd, closed⟩ := h
  have all : ∀ x : V, x ∈ nodes → Derivation T x := by
    apply OpenTuring.ArithmeticModel.order_induction
    · definability
    · intro x ih hx
      have rule := (closed x hx).1
      have bounded := Fixpoint.Construction.StrongFinite.strong_finite
        (c := Derivation.construction T) (v := ![]) rule
      apply ((Derivation.construction T).case (v := ![])).mpr
      exact (Derivation.construction T).monotone (v := ![])
        (C := {y : V | y ∈ nodes ∧ y < x})
        (C' := {y : V | Derivation T y})
        (fun y hy => ih y hy.2 hy.1) bounded
  exact all d hd

/-- Unfolding a restricted proof retains the restriction on each premise. -/
theorem rule {allow : V → Prop} {d : V} (h : Restricted T allow d) :
    Derivation.Phi T {x | Restricted T allow x} d := by
  obtain ⟨nodes, hd, closed⟩ := h
  exact (Derivation.construction T).monotone (v := ![])
    (C := {x : V | x ∈ nodes}) (C' := {x : V | Restricted T allow x})
    (fun x hx => ⟨nodes, hx, closed⟩) (closed d hd).1

theorem leaf {allow : V → Prop} {d : V}
    (rule : Derivation.Phi T ∅ d) (permitted : allow d) : Restricted T allow d := by
  have emptyRule : Derivation.Phi T {x : V | x ∈ (∅ : V)} d := by simpa using rule
  exact ⟨insert d (∅ : V), by simp, (Closed.empty allow).insert emptyRule permitted⟩

theorem unary {allow : V → Prop} {d premise : V}
    (h : Restricted T allow premise) (rule : Derivation.Phi T {premise} d)
    (permitted : allow d) : Restricted T allow d := by
  obtain ⟨nodes, hp, closed⟩ := h
  have adapted : Derivation.Phi T {x | x ∈ nodes} d :=
    (Derivation.construction T).monotone (v := ![]) (by
      intro x hx
      simpa only [Set.mem_singleton_iff] using hx ▸ hp) rule
  exact ⟨insert d nodes, by simp, closed.insert adapted permitted⟩

theorem binary {allow : V → Prop} {d left right : V}
    (hl : Restricted T allow left) (hr : Restricted T allow right)
    (rule : Derivation.Phi T {left, right} d) (permitted : allow d) :
    Restricted T allow d := by
  obtain ⟨leftNodes, hlm, hlc⟩ := hl
  obtain ⟨rightNodes, hrm, hrc⟩ := hr
  have adapted : Derivation.Phi T {x | x ∈ leftNodes ∪ rightNodes} d :=
    (Derivation.construction T).monotone (v := ![]) (by
      intro x hx
      rcases hx with rfl | rfl
      · exact mem_cup_iff.mpr (Or.inl hlm)
      · exact mem_cup_iff.mpr (Or.inr hrm)) rule
  exact ⟨insert d (leftNodes ∪ rightNodes), by simp,
    (hlc.union hrc).insert adapted permitted⟩


/-- Assemble a restricted derivation from one checked rule and its restricted
premises. The number of premises is the existing calculus's fixed arity. -/
theorem intro {allow : V → Prop} {d : V}
    (rule : Derivation.Phi T {x | Restricted T allow x} d)
    (permitted : allow d) : Restricted T allow d := by
  rcases rule with ⟨valid,
    (⟨s,p,rfl,hp,hn⟩ | ⟨s,rfl,hp⟩ | ⟨s,p,q,dp,dq,rfl,hp,hdp,hdq⟩ |
    ⟨s,p,q,d,rfl,hp,hd⟩ | ⟨s,p,d,rfl,hp,hd⟩ | ⟨s,p,t,d,rfl,hp,ht,hd⟩ |
    ⟨s,d,rfl,sub,hd⟩ | ⟨s,d,rfl,eq,hd⟩ | ⟨s,p,d₁,d₂,rfl,h₁,h₂⟩ |
    ⟨s,p,rfl,hp,mem⟩)⟩
  · apply leaf (permitted := permitted)
    exact ⟨valid, Or.inl ⟨s,p,rfl,hp,hn⟩⟩
  · apply leaf (permitted := permitted)
    exact ⟨valid, Or.inr (Or.inl ⟨s,rfl,hp⟩)⟩
  · apply binary hdp.2 hdq.2 (permitted := permitted)
    refine ⟨valid, ?_⟩
    disj 3
    exact ⟨s,p,q,dp,dq,rfl,hp,⟨hdp.1,by simp⟩,⟨hdq.1,by simp⟩⟩
  · apply unary hd.2 (permitted := permitted)
    refine ⟨valid, ?_⟩
    disj 4
    exact ⟨s,p,q,d,rfl,hp,hd.1,by simp⟩
  · apply unary hd.2 (permitted := permitted)
    refine ⟨valid, ?_⟩
    disj 5
    exact ⟨s,p,d,rfl,hp,hd.1,by simp⟩
  · apply unary hd.2 (permitted := permitted)
    refine ⟨valid, ?_⟩
    disj 6
    exact ⟨s,p,t,d,rfl,hp,ht,hd.1,by simp⟩
  · apply unary hd (permitted := permitted)
    refine ⟨valid, ?_⟩
    disj 7
    exact ⟨s,d,rfl,sub,by simp⟩
  · apply unary hd (permitted := permitted)
    refine ⟨valid, ?_⟩
    disj 8
    exact ⟨s,d,rfl,eq,by simp⟩
  · apply binary h₁.2 h₂.2 (permitted := permitted)
    refine ⟨valid, ?_⟩
    disj 9
    exact ⟨s,p,d₁,d₂,rfl,⟨h₁.1,by simp⟩,⟨h₂.1,by simp⟩⟩
  · apply leaf (permitted := permitted)
    refine ⟨valid, ?_⟩
    disj 10
    exact ⟨s,p,rfl,hp,mem⟩

theorem iff_rule {allow : V → Prop} {d : V} :
    Restricted T allow d ↔ allow d ∧ Derivation.Phi T {x | Restricted T allow x} d :=
  ⟨fun h => ⟨h.allowed,h.rule⟩, fun h => intro h.2 h.1⟩

/-- With no restriction, the finite-node representation accepts exactly the
existing internally coded derivations. -/
theorem unrestricted {d : V} : Restricted T (fun _ => True) d ↔ Derivation T d := by
  constructor
  · exact derivation
  · intro hd
    have predicate : ℒₒᵣ-predicate (fun x : V => Restricted T (fun _ => True) x) :=
      restricted_defined (by definability)
    apply OpenTuring.ArithmeticModel.order_induction
      (P := fun x : V => Derivation T x → Restricted T (fun _ => True) x) ?_ ?_ d hd
    · let := predicate
      definability
    · intro x ih hx
      apply intro (permitted := trivial)
      have rule : Derivation.Phi T {y | Derivation T y} x := hx.case
      have bounded := Fixpoint.Construction.StrongFinite.strong_finite
        (c := Derivation.construction T) (v := ![]) rule
      exact (Derivation.construction T).monotone (v := ![])
        (C := {y : V | Derivation T y ∧ y < x})
        (C' := {y : V | Restricted T (fun _ => True) y})
        (fun y hy => ih y hy.2 hy.1) bounded

end Restricted
end OpenTuring.FirstOrder.InternalProof
