module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.UltrapowerEvents
public import OpenTuring.SetTheory.Classes.RelativeConstructibleModel

public section

open OpenTuring.SetTheory.Classes (base_in_class class_mem)

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint)

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes (ultrapowerEqDef ultrapowerMemDef)
open OpenTuring.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] {X : V}

local notation "Point" => ConstructiblePoint X

/-- A predicate holds on a set belonging to the constructible ultrafilter. -/
@[expose] def Large (U : V) (P : Point → Prop) : Prop := ∃ A ∈ U, ∀ t : Point, t.val ∈ A → P t

theorem large_mono {U : V} {P Q : Point → Prop} (given : Large U P) (implies : ∀ t, P t → Q t) : Large U Q := by
  obtain ⟨A, measure, holds⟩ := given
  exact ⟨A, measure, fun t inside => implies t (holds t inside)⟩

theorem large_congr_on_carrier {U : V} (filter : UltrafilterOn X U) {P Q : Point → Prop}
    (agrees : ∀ t : Point, t.val ∈ X → (P t ↔ Q t)) : Large U P ↔ Large U Q := by
  constructor
  · rintro ⟨A, measured, holds⟩
    exact ⟨A, measured, fun t ht => (agrees t ((filter.2.1 A measured).1 _ ht)).mp (holds t ht)⟩
  · rintro ⟨A, measured, holds⟩
    exact ⟨A, measured, fun t ht => (agrees t ((filter.2.1 A measured).1 _ ht)).mpr (holds t ht)⟩

theorem large_true {U : V} (filter : UltrafilterOn X U) : Large U (fun _ : Point => True) :=
  ⟨X, filter.1, fun _ _ => trivial⟩

theorem not_large_false {U : V} (filter : UltrafilterOn X U) : ¬Large U (fun _ : Point => False) := by
  rintro ⟨A, inU, impossible⟩
  obtain ⟨included, known, nonempty⟩ := filter.2.1 A inU
  obtain ⟨t, member⟩ := (ne_empty_iff_isNonempty.mp nonempty).nonempty
  exact impossible ⟨t, class_mem known member⟩ member

theorem large_and {U : V} (filter : UltrafilterOn X U) (P Q : Point → Prop) :
    Large U (fun t => P t ∧ Q t) ↔ Large U P ∧ Large U Q := by
  constructor
  · exact fun both => ⟨large_mono both (fun _ h => h.1), large_mono both (fun _ h => h.2)⟩
  · rintro ⟨⟨A, inA, left⟩, ⟨B, inB, right⟩⟩
    obtain ⟨C, inC, subA, subB⟩ := filter.2.2.1 A inA B inB
    exact ⟨C, inC, fun t member => ⟨left t (subA t.val member), right t (subB t.val member)⟩⟩

private theorem represented_event_large {U : V} (filter : UltrafilterOn X U) (P : Point → Prop) (S : Point)
    (reads : ∀ t : Point, t.val ∈ S.val ↔ t.val ∈ X ∧ P t) : S.val ∈ U ↔ Large U P := by
  constructor
  · exact fun inU => ⟨S.val, inU, fun t holds => ((reads t).mp holds).2⟩
  · rintro ⟨A, inU, holds⟩
    have included : A ⊆ S.val := by
      intro t ht
      have sub := (filter.2.1 A inU).1 t ht
      let pt : Point := ⟨t, class_mem (base_in_class X) sub⟩
      exact (reads pt).mpr ⟨sub, holds pt ht⟩
    have bounded : S.val ⊆ X := fun t ht => ((reads ⟨t, class_mem S.property ht⟩).mp ht).1
    exact filter.2.2.2.1 A inU S.val included bounded S.property

theorem event_large {U : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (filter : UltrafilterOn X U)
    (P : Point → Prop) (defined : ℒₛₑₜ-predicate P) : (event P defined).val ∈ U ↔ Large U P :=
  represented_event_large filter P (event P defined) (mem_event P defined)

theorem large_not {U : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (filter : UltrafilterOn X U)
    (P : Point → Prop) (defined : ℒₛₑₜ-predicate P) : Large U (fun t => ¬P t) ↔ ¬Large U P := by
  constructor
  · intro no yes
    exact not_large_false filter (large_mono ((large_and filter P (fun t => ¬P t)).mpr ⟨yes, no⟩)
      (fun _ h => h.2 h.1))
  · intro no
    let A := event P defined
    have reject : A.val ∉ U := fun inU => no ((event_large filter P defined).mp inU)
    have choice := filter.2.2.2.2 A.val (event_subset P defined) A.property
    obtain ⟨B, inU, complement⟩ := choice.resolve_left reject
    refine ⟨B, inU, fun t member positive => ?_⟩
    have inside := (filter.2.1 B inU).1 t.val member
    exact ((complement t.val inside).mp member) ((mem_event P defined t).mpr ⟨inside, positive⟩)

theorem large_or {U : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (filter : UltrafilterOn X U)
    {P Q : Point → Prop} (defined : ℒₛₑₜ-predicate P) :
    Large U (fun t => P t ∨ Q t) ↔ Large U P ∨ Large U Q := by
  constructor
  · intro either
    by_cases left : Large U P
    · exact .inl left
    · have no := (large_not filter P defined).mpr left
      exact .inr (large_mono ((large_and filter _ _).mpr ⟨either, no⟩)
        (fun _ h => h.1.resolve_left h.2))
  · rintro (left | right)
    · exact large_mono left (fun _ => Or.inl)
    · exact large_mono right (fun _ => Or.inr)

theorem large_imply {U : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (filter : UltrafilterOn X U)
    (P Q : Point → Prop) (defined : ℒₛₑₜ-predicate P) :
    Large U (fun t => P t → Q t) ↔ (Large U P → Large U Q) := by
  constructor
  · intro implication fact
    exact large_mono ((large_and filter P (fun t => P t → Q t)).mpr ⟨fact, implication⟩) (fun _ h => h.2 h.1)
  · intro entailment
    by_cases yes : Large U P
    · exact large_mono (entailment yes) fun _ truth _ => truth
    · exact large_mono ((large_not filter P defined).mpr yes) fun _ truth fact => (truth fact).elim

@[expose] def EqualModulo (U : V) (g h : Representative X) : Prop := Large U (fun t => g.value t = h.value t)

@[expose] def MemberModulo (U : V) (g h : Representative X) : Prop := Large U (fun t => g.value t ∈ h.value t)

@[expose] def measureSetoid (U : V) (filter : UltrafilterOn X U) : Setoid (Representative X) where
  r := EqualModulo U
  iseqv :=
    ⟨fun _ => large_mono (large_true filter) (fun _ _ => rfl),
      fun h => large_mono h (fun _ equality => equality.symm),
      fun h₁ h₂ => large_mono ((large_and filter _ _).mpr ⟨h₁, h₂⟩) (fun _ pair => pair.1.trans pair.2)⟩

theorem member_congr {U : V} (filter : UltrafilterOn X U) {g h g' h' : Representative X}
    (left : EqualModulo U g g') (right : EqualModulo U h h') : MemberModulo U g h ↔ MemberModulo U g' h' := by
  have together := (large_and filter _ _).mpr ⟨left, right⟩
  have transport (t : Point) (equalities : g.value t = g'.value t ∧ h.value t = h'.value t) :
      g.value t ∈ h.value t ↔ g'.value t ∈ h'.value t := by rw [equalities.1, equalities.2]
  exact ⟨fun membership => large_mono ((large_and filter _ _).mpr ⟨together, membership⟩)
      (fun t h => (transport t h.1).mp h.2),
    fun membership => large_mono ((large_and filter _ _).mpr ⟨together, membership⟩)
      (fun t h => (transport t h.1).mpr h.2)⟩

abbrev Ultrapower (U : V) (filter : UltrafilterOn X U) := Quotient (measureSetoid U filter)

instance (U : V) (filter : UltrafilterOn X U) : SetStructure (Ultrapower U filter) where
  mem container element := Quotient.liftOn₂ element container (MemberModulo U)
    (fun _ _ _ _ left right => propext (member_congr filter left right))

@[expose] def ofRepresentative {U : V} (filter : UltrafilterOn X U) (g : Representative X) : Ultrapower U filter := Quotient.mk _ g

theorem quotient_equal {U : V} (filter : UltrafilterOn X U) (g h : Representative X) :
    ofRepresentative filter g = ofRepresentative filter h ↔ EqualModulo U g h := by
  change Quotient.mk (measureSetoid U filter) g = Quotient.mk (measureSetoid U filter) h ↔
    (measureSetoid U filter).r g h
  exact ⟨Quotient.exact, Quotient.sound⟩

theorem quotient_member {U : V} (filter : UltrafilterOn X U) (g h : Representative X) :
    ofRepresentative filter g ∈ ofRepresentative filter h ↔ MemberModulo U g h := Iff.rfl

section Decoded

variable [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

instance {U : V} (filter : UltrafilterOn X U) : Nonempty (Ultrapower U filter) :=
  ⟨ofRepresentative filter (Representative.constant (basePoint X))⟩

theorem quotient_equal_code {U : V} (filter : UltrafilterOn X U) (g h : Representative X) :
    ultrapowerEqDef.Evalb ![U, g.graph.val, h.graph.val] ↔ ofRepresentative filter g = ofRepresentative filter h :=
  (ultrapower_equality_event U filter g h).trans ((represented_event_large filter _ _ (mem_binaryEvent g h _ _)).trans
    (quotient_equal filter g h).symm)

theorem quotient_member_code {U : V} (filter : UltrafilterOn X U) (g h : Representative X) :
    ultrapowerMemDef.Evalb ![U, g.graph.val, h.graph.val] ↔ ofRepresentative filter g ∈ ofRepresentative filter h :=
  (ultrapower_membership_event U filter g h).trans ((represented_event_large filter _ _ (mem_binaryEvent g h _ _)).trans
    (quotient_member filter g h).symm)

end Decoded

end OpenTuring.Theory.I0.Iteration
