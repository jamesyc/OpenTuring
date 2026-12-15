module
public import OpenTuring.FirstOrder.InternalProof.Height

/-! Construction and elimination of finite proof-height annotations. -/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalProof
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]
variable {T : Theory L} [T.Δ₁]

namespace HasHeight

theorem intro {allow : V → Prop} {height d : V}
    (rule : Derivation.Phi T {child | ∃ k < height, HasHeight T allow k child} d)
    (permitted : allow d) : HasHeight T allow height d := by
  rcases rule with ⟨valid,
    (⟨s,p,rfl,hp,hn⟩ | ⟨s,rfl,hp⟩ | ⟨s,p,q,dp,dq,rfl,hp,hdp,hdq⟩ |
    ⟨s,p,q,d,rfl,hp,hd⟩ | ⟨s,p,d,rfl,hp,hd⟩ | ⟨s,p,t,d,rfl,hp,ht,hd⟩ |
    ⟨s,d,rfl,sub,hd⟩ | ⟨s,d,rfl,eq,hd⟩ | ⟨s,p,d₁,d₂,rfl,h₁,h₂⟩ |
    ⟨s,p,rfl,hp,mem⟩)⟩
  · apply leaf (permitted := permitted)
    exact ⟨valid,Or.inl ⟨s,p,rfl,hp,hn⟩⟩
  · apply leaf (permitted := permitted)
    exact ⟨valid,Or.inr (Or.inl ⟨s,rfl,hp⟩)⟩
  · obtain ⟨hl,smallLeft,leftProof⟩ := hdp.2
    obtain ⟨hr,smallRight,rightProof⟩ := hdq.2
    apply binary leftProof rightProof smallLeft smallRight (permitted := permitted)
    refine ⟨valid,?_⟩
    disj 3
    exact ⟨s,p,q,dp,dq,rfl,hp,⟨hdp.1,by simp⟩,⟨hdq.1,by simp⟩⟩
  · obtain ⟨k,small,childProof⟩ := hd.2
    apply unary childProof small (permitted := permitted)
    refine ⟨valid,?_⟩
    disj 4
    exact ⟨s,p,q,d,rfl,hp,hd.1,by simp⟩
  · obtain ⟨k,small,childProof⟩ := hd.2
    apply unary childProof small (permitted := permitted)
    refine ⟨valid,?_⟩
    disj 5
    exact ⟨s,p,d,rfl,hp,hd.1,by simp⟩
  · obtain ⟨k,small,childProof⟩ := hd.2
    apply unary childProof small (permitted := permitted)
    refine ⟨valid,?_⟩
    disj 6
    exact ⟨s,p,t,d,rfl,hp,ht,hd.1,by simp⟩
  · obtain ⟨k,small,childProof⟩ := hd
    apply unary childProof small (permitted := permitted)
    refine ⟨valid,?_⟩
    disj 7
    exact ⟨s,d,rfl,sub,by simp⟩
  · obtain ⟨k,small,childProof⟩ := hd
    apply unary childProof small (permitted := permitted)
    refine ⟨valid,?_⟩
    disj 8
    exact ⟨s,d,rfl,eq,by simp⟩
  · obtain ⟨hl,smallLeft,leftProof⟩ := h₁.2
    obtain ⟨hr,smallRight,rightProof⟩ := h₂.2
    apply binary leftProof rightProof smallLeft smallRight (permitted := permitted)
    refine ⟨valid,?_⟩
    disj 9
    exact ⟨s,p,d₁,d₂,rfl,⟨h₁.1,by simp⟩,⟨h₂.1,by simp⟩⟩
  · apply leaf (permitted := permitted)
    refine ⟨valid,?_⟩
    disj 10
    exact ⟨s,p,rfl,hp,mem⟩

theorem iff_rule {allow : V → Prop} {height d : V} :
    HasHeight T allow height d ↔ allow d ∧
      Derivation.Phi T {child | ∃ k < height, HasHeight T allow k child} d :=
  ⟨fun h => ⟨h.allowed,h.rule⟩,fun h => intro h.2 h.1⟩

/-- Forget height annotations while preserving every node restriction. -/
theorem restricted {allow : V → Prop} (defined : ℒₒᵣ-predicate allow)
    {height d : V} (h : HasHeight T allow height d) : Restricted T allow d := by
  obtain ⟨nodes,member,closed⟩ := h
  have predicate : ℒₒᵣ-predicate (fun d : V =>
      ∀ height, ⟪d,height⟫ ∈ nodes → Restricted T allow d) := by
    let := restricted_defined (T := T) defined
    definability
  have all : ∀ d : V, ∀ height, ⟪d,height⟫ ∈ nodes → Restricted T allow d := by
    apply OpenTuring.ArithmeticModel.order_induction predicate
    intro d ih height member
    have localRule : Derivation.Phi T {child | Earlier nodes height child} d := by
      simpa only [HeightRule,pi₁_pair,pi₂_pair] using (closed _ member).1
    have bounded := Fixpoint.Construction.StrongFinite.strong_finite
      (c := Derivation.construction T) (v := ![]) localRule
    apply Restricted.intro (permitted := by
      simpa only [pi₁_pair] using (closed _ member).2)
    exact (Derivation.construction T).monotone (v := ![])
      (C := {child | Earlier nodes height child ∧ child < d})
      (C' := {child | Restricted T allow child})
      (fun child ⟨⟨k,_,mem⟩,small⟩ => ih child small k mem) bounded
  exact all d height member

/-- The proof code itself is an available height bound. This supplies an
annotation for every restricted proof, including nonstandard codes. -/
theorem of_restricted {allow : V → Prop} (defined : ℒₒᵣ-predicate allow)
    {d : V} (h : Restricted T allow d) : HasHeight T allow d d := by
  have predicate : ℒₒᵣ-predicate (fun d : V =>
      Restricted T allow d → HasHeight T allow d d) := by
    let := restricted_defined (T := T) defined
    let := hasHeight_defined (T := T) defined
    definability
  apply OpenTuring.ArithmeticModel.order_induction predicate ?_ d h
  intro d ih h
  apply intro (permitted := h.allowed)
  have bounded := Fixpoint.Construction.StrongFinite.strong_finite
    (c := Derivation.construction T) (v := ![]) h.rule
  exact (Derivation.construction T).monotone (v := ![])
    (C := {child | Restricted T allow child ∧ child < d})
    (C' := {child | ∃ k < d, HasHeight T allow k child})
    (fun child ⟨proof,small⟩ => ⟨child,small,ih child small proof⟩) bounded

end HasHeight
end OpenTuring.FirstOrder.InternalProof
