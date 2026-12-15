module
public import OpenTuring.FirstOrder.InternalProof.RankedRules

/-! # Heights for internally coded derivations

An annotation pairs each existing proof code with an internal natural number.
Premise annotations are strictly smaller. Annotations live in an internally
finite node set, so this also describes nonstandard proofs and heights.
-/
@[expose] public section
namespace OpenTuring.FirstOrder.InternalProof
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
variable {L : Language} [L.Encodable] [L.LORDefinable]
variable (T : Theory L) [T.Δ₁]

/-- Premises recorded below a specified internal height. -/
def Earlier (nodes height d : V) : Prop := ∃ h < height, ⟪d,h⟫ ∈ nodes

/-- A local rule with a strictly smaller height on each premise. -/
def HeightRule (nodes record : V) : Prop :=
  Derivation.Phi T {d | Earlier nodes (π₂ record) d} (π₁ record)

/-- A finite family of valid height annotations and restricted proof nodes. -/
def HeightClosed (allow : V → Prop) (nodes : V) : Prop :=
  ∀ record ∈ nodes, HeightRule T nodes record ∧ allow (π₁ record)

/-- The original proof code admits a finite family of height annotations. -/
def HasHeight (allow : V → Prop) (height d : V) : Prop :=
  ∃ nodes, ⟪d,height⟫ ∈ nodes ∧ HeightClosed T allow nodes

variable {T}

private theorem earlier_defined : ℒₒᵣ-relation
    (fun parameter d : V => Earlier (π₁ parameter) (π₂ parameter) d) := by
  unfold Earlier
  definability

private theorem heightRule_defined : ℒₒᵣ-relation (HeightRule (V := V) T) := by
  change ℒₒᵣ-relation (fun nodes record : V =>
    Derivation.Phi T {child | Earlier nodes (π₂ record) child} (π₁ record))
  have relation := phi_relation_defined (V := V) (T := T) (earlier_defined (V := V))
  let := relation
  have composed : ℒₒᵣ-relation (fun nodes record : V =>
      Derivation.Phi T {d | Earlier (π₁ ⟪nodes,π₂ record⟫) (π₂ ⟪nodes,π₂ record⟫) d}
        (π₁ record)) := by
    exact Language.DefinableRel.comp
      (P := fun parameter d : V =>
        Derivation.Phi T {child | Earlier (π₁ parameter) (π₂ parameter) child} d)
      (by definability) (by definability)
  simpa only [HeightRule,pi₁_pair,pi₂_pair] using composed

theorem heightClosed_defined {allow : V → Prop} (defined : ℒₒᵣ-predicate allow) :
    ℒₒᵣ-predicate (HeightClosed T allow) := by
  let := defined
  let := heightRule_defined (T := T) (V := V)
  unfold HeightClosed
  definability

theorem hasHeight_defined {allow : V → Prop} (defined : ℒₒᵣ-predicate allow) :
    ℒₒᵣ-relation (HasHeight T allow) := by
  let := heightClosed_defined (T := T) defined
  unfold HasHeight
  definability

namespace HeightClosed

@[simp] theorem empty (allow : V → Prop) : HeightClosed T allow (∅ : V) := by
  intro record h
  simp at h

theorem union {allow : V → Prop} {left right : V}
    (hl : HeightClosed T allow left) (hr : HeightClosed T allow right) :
    HeightClosed T allow (left ∪ right) := by
  intro record h
  rcases mem_cup_iff.mp h with h | h
  · refine ⟨?_,(hl record h).2⟩
    exact (Derivation.construction T).monotone (v := ![])
      (C := {d | Earlier left (π₂ record) d})
      (C' := {d | Earlier (left ∪ right) (π₂ record) d})
      (fun _ ⟨height,small,mem⟩ => ⟨height,small,mem_cup_iff.mpr (Or.inl mem)⟩)
      (hl record h).1
  · refine ⟨?_,(hr record h).2⟩
    exact (Derivation.construction T).monotone (v := ![])
      (C := {d | Earlier right (π₂ record) d})
      (C' := {d | Earlier (left ∪ right) (π₂ record) d})
      (fun _ ⟨height,small,mem⟩ => ⟨height,small,mem_cup_iff.mpr (Or.inr mem)⟩)
      (hr record h).1

theorem insert {allow : V → Prop} {nodes d height : V}
    (h : HeightClosed T allow nodes)
    (rule : Derivation.Phi T {child | Earlier nodes height child} d)
    (permitted : allow d) : HeightClosed T allow (Insert.insert ⟪d,height⟫ nodes) := by
  intro record member
  rcases mem_bitInsert_iff.mp member with rfl | member
  · refine ⟨?_,by simpa only [pi₁_pair] using permitted⟩
    change Derivation.Phi T {child | Earlier (Insert.insert ⟪d,height⟫ nodes) (π₂ ⟪d,height⟫) child}
      (π₁ ⟪d,height⟫)
    simp only [pi₁_pair,pi₂_pair]
    exact (Derivation.construction T).monotone (v := ![])
      (C := {child | Earlier nodes height child})
      (C' := {child | Earlier (Insert.insert ⟪d,height⟫ nodes) height child})
      (fun _ ⟨k,small,mem⟩ => ⟨k,small,mem_bitInsert_iff.mpr (Or.inr mem)⟩) rule
  · refine ⟨?_,(h record member).2⟩
    exact (Derivation.construction T).monotone (v := ![])
      (C := {child | Earlier nodes (π₂ record) child})
      (C' := {child | Earlier (Insert.insert ⟪d,height⟫ nodes) (π₂ record) child})
      (fun _ ⟨k,small,mem⟩ => ⟨k,small,mem_bitInsert_iff.mpr (Or.inr mem)⟩)
      (h record member).1

end HeightClosed

namespace HasHeight

theorem allowed {allow : V → Prop} {height d : V} (h : HasHeight T allow height d) :
    allow d := by
  obtain ⟨nodes,member,closed⟩ := h
  simpa only [pi₁_pair] using (closed _ member).2

theorem rule {allow : V → Prop} {height d : V} (h : HasHeight T allow height d) :
    Derivation.Phi T {child | ∃ k < height, HasHeight T allow k child} d := by
  obtain ⟨nodes,member,closed⟩ := h
  have localRule : Derivation.Phi T {child | Earlier nodes height child} d := by
    simpa only [HeightRule,pi₁_pair,pi₂_pair] using (closed _ member).1
  exact (Derivation.construction T).monotone (v := ![])
    (C := {child | Earlier nodes height child})
    (C' := {child | ∃ k < height, HasHeight T allow k child})
    (fun _ ⟨k,small,mem⟩ => ⟨k,small,nodes,mem,closed⟩) localRule

theorem derivation {allow : V → Prop} {height d : V} (h : HasHeight T allow height d) :
    Derivation T d := by
  obtain ⟨nodes,member,closed⟩ := h
  have all : ∀ d : V, ∀ height, ⟪d,height⟫ ∈ nodes → Derivation T d := by
    apply OpenTuring.ArithmeticModel.order_induction
    · definability
    · intro d ih height member
      have localRule : Derivation.Phi T {child | Earlier nodes height child} d := by
        simpa only [HeightRule,pi₁_pair,pi₂_pair] using (closed _ member).1
      have bounded := Fixpoint.Construction.StrongFinite.strong_finite
        (c := Derivation.construction T) (v := ![]) localRule
      apply ((Derivation.construction T).case (v := ![])).mpr
      exact (Derivation.construction T).monotone (v := ![])
        (C := {child | Earlier nodes height child ∧ child < d})
        (C' := {child | Derivation T child})
        (fun child ⟨⟨k,_,mem⟩,small⟩ => ih child small k mem) bounded
  exact all d height member

theorem monotone {allow : V → Prop} {small large d : V}
    (h : HasHeight T allow small d) (bound : small ≤ large) : HasHeight T allow large d := by
  obtain ⟨nodes,member,closed⟩ := h
  have localRule : Derivation.Phi T {child | Earlier nodes small child} d := by
    simpa only [HeightRule,pi₁_pair,pi₂_pair] using (closed _ member).1
  have adapted : Derivation.Phi T {child | Earlier nodes large child} d :=
    (Derivation.construction T).monotone (v := ![])
      (C := {child | Earlier nodes small child})
      (C' := {child | Earlier nodes large child})
      (fun _ ⟨k,less,mem⟩ => ⟨k,lt_of_lt_of_le less bound,mem⟩) localRule
  exact ⟨Insert.insert ⟪d,large⟫ nodes,by simp,closed.insert adapted (by
    simpa only [pi₁_pair] using (closed _ member).2)⟩

theorem leaf {allow : V → Prop} {height d : V}
    (rule : Derivation.Phi T ∅ d) (permitted : allow d) : HasHeight T allow height d := by
  have adapted : Derivation.Phi T {child | Earlier (∅ : V) height child} d :=
    (Derivation.construction T).monotone (v := ![]) (C := ∅)
      (C' := {child | Earlier (∅ : V) height child}) (by simp) rule
  exact ⟨Insert.insert ⟪d,height⟫ (∅ : V),by simp,(HeightClosed.empty allow).insert adapted permitted⟩

theorem unary {allow : V → Prop} {height childHeight d child : V}
    (h : HasHeight T allow childHeight child) (small : childHeight < height)
    (rule : Derivation.Phi T {child} d) (permitted : allow d) : HasHeight T allow height d := by
  obtain ⟨nodes,member,closed⟩ := h
  have adapted : Derivation.Phi T {e | Earlier nodes height e} d :=
    (Derivation.construction T).monotone (v := ![])
      (C := {child}) (C' := {e | Earlier nodes height e}) (by
        intro e eq
        cases eq
        exact ⟨childHeight,small,member⟩) rule
  exact ⟨Insert.insert ⟪d,height⟫ nodes,by simp,closed.insert adapted permitted⟩

theorem binary {allow : V → Prop} {height leftHeight rightHeight d left right : V}
    (hl : HasHeight T allow leftHeight left) (hr : HasHeight T allow rightHeight right)
    (smallLeft : leftHeight < height) (smallRight : rightHeight < height)
    (rule : Derivation.Phi T {left,right} d) (permitted : allow d) :
    HasHeight T allow height d := by
  obtain ⟨leftNodes,leftMember,leftClosed⟩ := hl
  obtain ⟨rightNodes,rightMember,rightClosed⟩ := hr
  have adapted : Derivation.Phi T {e | Earlier (leftNodes ∪ rightNodes) height e} d :=
    (Derivation.construction T).monotone (v := ![])
      (C := {left,right}) (C' := {e | Earlier (leftNodes ∪ rightNodes) height e}) (by
        intro e mem
        rcases mem with rfl | rfl
        · exact ⟨leftHeight,smallLeft,mem_cup_iff.mpr (Or.inl leftMember)⟩
        · exact ⟨rightHeight,smallRight,mem_cup_iff.mpr (Or.inr rightMember)⟩) rule
  exact ⟨Insert.insert ⟪d,height⟫ (leftNodes ∪ rightNodes),by simp,
    (leftClosed.union rightClosed).insert adapted permitted⟩

end HasHeight
end OpenTuring.FirstOrder.InternalProof
