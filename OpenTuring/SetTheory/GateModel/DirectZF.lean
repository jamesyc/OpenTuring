module
public import OpenTuring.SetTheory.GateModel.Hull
public import OpenTuring.SetTheory.GateModel.Interp
public import Foundation.FirstOrder.SetTheory.ZF.Basic
public import OpenTuring.SetTheory.GateModel.FiniteAxioms

/-! Extensionality, Foundation and binary intersections turn the definable
hull operations into a model of ZF on the supplied membership structure. -/

@[expose] public section
namespace OpenTuring.GateModel.Direct
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.GateModel

variable {V : Type*} [SetStructure V]

/-- Only the three finite extra semantic assumptions used in the direct
bridge.  This record contains no Separation, Replacement, or ZF assumption. -/
structure FiniteAxioms (V : Type*) [SetStructure V] : Prop where
  ext : ∀ x y : V, (∀ z, z ∈ x ↔ z ∈ y) → x = y
  foundation : OpenTuring.GateModel.Direct.Foundation (fun x y : V => x ∈ y)
  intersection : OpenTuring.GateModel.Direct.BinaryIntersection (fun x y : V => x ∈ y)

variable [Nonempty V] [GateHull V]

omit [Nonempty V] in
theorem not_mem_self (h : FiniteAxioms V) (a : V) : a ∉ a := by
  obtain ⟨s, hs⟩ := OpenTuring.GateModel.exists_singleton a
  obtain ⟨m, hm, hmin⟩ := h.foundation s ⟨a, hs.mem_self⟩
  have hma : m = a := hs.eq hm
  subst m
  intro haa
  exact hmin a haa hs.mem_self

/-- Literal Separation in the original structure, for definable predicates
with any finite list of parameters. -/
theorem exists_separation (h : FiniteAxioms V) (A : V) (P : V → Prop)
    (hP : ℒₛₑₜ-predicate P) :
    ∃ S : V, ∀ x, x ∈ S ↔ x ∈ A ∧ P x := by
  obtain ⟨e, he⟩ := OpenTuring.GateModel.exists_isEmpty (V := V)
  let R : V → V → Prop := fun u v =>
    (SetTheory.IsEmpty u ∧ v = A) ∨ (IsSingletonOf u v ∧ v ∈ A ∧ P v)
  obtain ⟨C, hC⟩ := GateHull.hull R (by definability) e A
  have hAC : A ∈ C := hC.start (Or.inl ⟨he, rfl⟩)
  obtain ⟨S, hS⟩ := h.intersection C A
  refine ⟨S, fun x => ⟨?_, ?_⟩⟩
  · intro hx
    obtain ⟨hxC, hxA⟩ := (hS x).mp hx
    obtain ⟨u, hu | hu⟩ := hC.pred hxC
    · exact (not_mem_self h A (hu.2 ▸ hxA)).elim
    · exact hu.2
  · rintro ⟨hxA, hxP⟩
    obtain ⟨s, hs⟩ := OpenTuring.GateModel.exists_singleton x
    have hsA : s ⊆ A := fun z hz => (hs.eq hz) ▸ hxA
    obtain ⟨v, hvC, hv | hv⟩ :=
      hC.cover hAC hsA (v := x) (Or.inr ⟨hs, hxA, hxP⟩)
    · exact (hv.1 x hs.mem_self).elim
    · have hxv : x = v := hv.1.eq hs.mem_self
      exact (hS x).mpr ⟨hxv.symm ▸ hvC, hxA⟩

omit [Nonempty V] in
/-- The pointed power hull already has exactly the required members. -/
theorem exists_power (A : V) : ∃ P : V, ∀ u, u ∈ P ↔ u ⊆ A := by
  let R : V → V → Prop := fun u v => v = u ∧ u ⊆ A
  obtain ⟨C, hC⟩ := GateHull.hull R (by definability) A A
  have hAC : A ∈ C := hC.start ⟨rfl, subset_refl A⟩
  refine ⟨C, fun u => ⟨?_, ?_⟩⟩
  · intro hu
    obtain ⟨p, hp, hpA⟩ := hC.pred hu
    exact hp ▸ hpA
  · intro hu
    obtain ⟨w, hw, hwu, _⟩ := hC.cover hAC hu (v := u) ⟨rfl, hu⟩
    exact hwu ▸ hw

theorem exists_transitive (A : V) :
    ∃ T : V, A ∈ T ∧ ∀ z ∈ T, ∀ w ∈ z, w ∈ T := by
  obtain ⟨e, he⟩ := OpenTuring.GateModel.exists_isEmpty (V := V)
  exact OpenTuring.GateModel.exists_transitive_superset he A

theorem exists_union (h : FiniteAxioms V) (A : V) :
    ∃ U : V, ∀ x, x ∈ U ↔ ∃ y ∈ A, x ∈ y := by
  obtain ⟨T, hAT, hT⟩ := exists_transitive A
  obtain ⟨U, hU⟩ := exists_separation h T (fun x => ∃ y ∈ A, x ∈ y) (by definability)
  refine ⟨U, fun x => ⟨fun hx => ((hU x).mp hx).2, ?_⟩⟩
  rintro ⟨y, hyA, hxy⟩
  exact (hU x).mpr ⟨hT y (hT A hAT y hyA) x hxy, y, hyA, hxy⟩

/-- Partial Collection with all collected elements certified as witnesses.
There is no function selecting one witness for each input. -/
theorem exists_collection (h : FiniteAxioms V) (A : V) (F : V → V → Prop)
    (hF : ℒₛₑₜ-relation F) :
    ∃ B : V, (∀ v ∈ B, ∃ x ∈ A, F x v) ∧
      ∀ x ∈ A, (∃ v, F x v) → ∃ v ∈ B, F x v := by
  obtain ⟨e, he⟩ := OpenTuring.GateModel.exists_isEmpty (V := V)
  let R : V → V → Prop := fun u v =>
    (SetTheory.IsEmpty u ∧ v = A) ∨ ∃ x ∈ A, IsSingletonOf u x ∧ F x v
  obtain ⟨C, hC⟩ := GateHull.hull R (by definability) e A
  have hAC : A ∈ C := hC.start (Or.inl ⟨he, rfl⟩)
  obtain ⟨B, hB⟩ := exists_separation h C (fun v => ∃ x ∈ A, F x v) (by definability)
  refine ⟨B, fun v hv => ((hB v).mp hv).2, ?_⟩
  rintro x hxA ⟨v, hxv⟩
  obtain ⟨s, hs⟩ := OpenTuring.GateModel.exists_singleton x
  have hsA : s ⊆ A := fun z hz => (hs.eq hz) ▸ hxA
  obtain ⟨w, hwC, hw | hw⟩ :=
    hC.cover hAC hsA (v := v) (Or.inr ⟨x, hxA, hs, hxv⟩)
  · exact (hw.1 x hs.mem_self).elim
  · obtain ⟨x', hx'A, hsx', hx'w⟩ := hw
    have hxx' : x = x' := hsx'.eq hs.mem_self
    have hxw : F x w := hxx'.symm ▸ hx'w
    exact ⟨w, (hB w).mpr ⟨hwC, x, hxA, hxw⟩, hxw⟩

/-- Partial-functional Replacement; functionality is only a relation
condition, and definability is retained explicitly. -/
theorem exists_replacement (h : FiniteAxioms V) (A : V) (F : V → V → Prop)
    (hF : ℒₛₑₜ-relation F) (hfun : ∀ x y z, F x y → F x z → y = z) :
    ∃ B : V, ∀ v, v ∈ B ↔ ∃ x ∈ A, F x v := by
  obtain ⟨B, hBs, hBc⟩ := exists_collection h A F hF
  refine ⟨B, fun v => ⟨hBs v, ?_⟩⟩
  rintro ⟨x, hxA, hxv⟩
  obtain ⟨w, hwB, hxw⟩ := hBc x hxA ⟨v, hxv⟩
  exact hfun x w v hxw hxv ▸ hwB

def Successor (x y : V) : Prop := ∀ z, z ∈ y ↔ z = x ∨ z ∈ x

instance Successor.definable : ℒₛₑₜ-relation (Successor (V := V)) := by
  unfold Successor
  definability

theorem exists_successor (h : FiniteAxioms V) (x : V) : ∃ y : V, Successor x y := by
  obtain ⟨T, hxT, hT⟩ := exists_transitive x
  obtain ⟨y, hy⟩ := exists_separation h T (fun z => z = x ∨ z ∈ x) (by definability)
  refine ⟨y, fun z => ⟨fun hz => ((hy z).mp hz).2, ?_⟩⟩
  intro hz
  exact (hy z).mpr ⟨hz.elim (fun hzx => hzx ▸ hxT) (hT x hxT z), hz⟩

omit [Nonempty V] [GateHull V] in
theorem successor_unique (h : FiniteAxioms V) {x y z : V}
    (hy : Successor x y) (hz : Successor x z) : y = z :=
  h.ext y z (fun w => (hy w).trans (hz w).symm)

theorem exists_insert (h : FiniteAxioms V) (a A : V) :
    ∃ I : V, ∀ z, z ∈ I ↔ z ∈ A ∨ z = a := by
  obtain ⟨s, hs⟩ := OpenTuring.GateModel.exists_singleton a
  obtain ⟨p, hp⟩ := OpenTuring.GateModel.exists_pair A s
  obtain ⟨I, hI⟩ := exists_union h p
  refine ⟨I, fun z => ⟨?_, ?_⟩⟩
  · intro hz
    obtain ⟨y, hyp, hzy⟩ := (hI z).mp hz
    rcases (hp y).mp hyp with rfl | rfl
    · exact Or.inl hzy
    · exact Or.inr (hs.eq hzy)
  · rintro (hz | rfl)
    · exact (hI z).mpr ⟨A, (hp A).mpr (Or.inl rfl), hz⟩
    · exact (hI z).mpr ⟨s, (hp s).mpr (Or.inr rfl), hs.mem_self⟩

/-- The exact universal form of Infinity used in Foundation's BST theory. -/
theorem exists_inductive (h : FiniteAxioms V) :
    ∃ I : V, (∀ E : V, SetTheory.IsEmpty E → E ∈ I) ∧
      ∀ X ∈ I, ∀ S : V, Successor X S → S ∈ I := by
  obtain ⟨e, he⟩ := OpenTuring.GateModel.exists_isEmpty (V := V)
  obtain ⟨s₀, hs₀⟩ := exists_successor h e
  obtain ⟨C, hC⟩ := GateHull.hull Successor inferInstance e s₀
  have hs₀C : s₀ ∈ C := hC.start hs₀
  obtain ⟨I, hI⟩ := exists_insert h e C
  refine ⟨I, ?_, ?_⟩
  · intro E hE
    have hEe : E = e := h.ext E e (fun z => iff_of_false (hE z) (he z))
    exact (hI E).mpr (Or.inr hEe)
  · intro X hXI S hS
    rcases (hI X).mp hXI with hXC | rfl
    · obtain ⟨w, hwC, hXw⟩ := hC.cover hXC (subset_refl X) hS
      have hwS : w = S := successor_unique h hXw hS
      exact (hI S).mpr (Or.inl (hwS ▸ hwC))
    · have hS₀ : S = s₀ := successor_unique h hS hs₀
      exact (hI S).mpr (Or.inl (hS₀.symm ▸ hs₀C))

theorem models_BST (h : FiniteAxioms V) : V↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧 := ⟨fun φ hφ => by
  cases hφ with
  | equality φ hφ =>
    exact (inferInstance : V↓[ℒₛₑₜ] ⊧* 𝗘𝗤 ℒₛₑₜ).models_set hφ
  | empty_set =>
    have hE : ∃ e : V, SetTheory.IsEmpty e := OpenTuring.GateModel.exists_isEmpty
    simpa [models_iff] using hE
  | extensionality =>
    have hExt : ∀ x y : V, x = y ↔ ∀ z, z ∈ x ↔ z ∈ y :=
      fun x y => ⟨fun hxy z => hxy ▸ Iff.rfl, h.ext x y⟩
    simpa [models_iff] using hExt
  | pairing =>
    have hPair : ∀ x y : V, ∃ z, ∀ w, w ∈ z ↔ w = x ∨ w = y :=
      OpenTuring.GateModel.exists_pair
    simpa [models_iff] using hPair
  | union =>
    have hUnion : ∀ x : V, ∃ y, ∀ z, z ∈ y ↔ ∃ w ∈ x, z ∈ w := exists_union h
    simpa [models_iff] using hUnion
  | power_set =>
    have hPower : ∀ x : V, ∃ y, ∀ z, z ∈ y ↔ z ⊆ x := exists_power
    simpa [models_iff] using hPower
  | infinity =>
    have hSucc : ∀ a b : V, (Semiformula.Eval ![a, b] Empty.elim) isSucc ↔
        ∀ z, z ∈ a ↔ z = b ∨ z ∈ b := fun a b => by simp [isSucc]
    simpa [models_iff, SetTheory.IsEmpty, Successor, hSucc] using exists_inductive h
  | foundation =>
    have hFound : ∀ x : V, IsNonempty x → ∃ y ∈ x, ∀ z ∈ x, z ∉ y := by
      intro x hx
      obtain ⟨y, hy, hmin⟩ := h.foundation x hx.nonempty
      exact ⟨y, hy, fun z hz hzy => hmin z hzy hz⟩
    simpa [models_iff] using hFound⟩

private theorem vec_one {M : Type*} (v : Fin 1 → M) : ![v 0] = v := by
  funext i
  rw [Subsingleton.elim i 0]
  rfl

private theorem vec_two {M : Type*} (v : Fin 2 → M) : ![v 0, v 1] = v := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rw [Subsingleton.elim j 0]; rfl

theorem models_SEP (h : FiniteAxioms V) : V↓[ℒₛₑₜ] ⊧* 𝗦𝗘𝗣 := ⟨fun φ hφ => by
  cases hφ with
  | separation φ =>
    have hSep : ∀ (f : ℕ → V) (x : V), ∃ y, ∀ z, z ∈ y ↔ z ∈ x ∧ φ.Eval ![z] f :=
      fun f x => exists_separation h x _
        (Language.Definable.of_iff (definable_eval φ f) fun v => by
          show φ.Eval ![v 0] f ↔ φ.Eval v f
          rw [vec_one])
    simpa [models_iff, Semiformula.eval_univCl, Axiom.separationSchema] using hSep⟩

theorem models_REPL (h : FiniteAxioms V) : V↓[ℒₛₑₜ] ⊧* 𝗥𝗘𝗣𝗟 := ⟨fun φ hφ => by
  cases hφ with
  | replacement φ =>
    have hRepl : ∀ f : ℕ → V, (∀ x, ∃! y, φ.Eval ![x, y] f) →
        ∀ X : V, ∃ Y, ∀ y, y ∈ Y ↔ ∃ x ∈ X, φ.Eval ![x, y] f :=
      fun f hf X => exists_replacement h X _
        (Language.Definable.of_iff (definable_eval φ f) fun v => by
          show φ.Eval ![v 0, v 1] f ↔ φ.Eval v f
          rw [vec_two])
        (fun A B C hB hC => (hf A).unique hB hC)
    simpa [models_iff, Semiformula.eval_univCl, Axiom.replacementSchema] using hRepl⟩

/-- GateHull plus the three finite extras yields the full standard first-order
ZF theory on the original membership structure, with both schema families. -/
theorem models_ZF (h : FiniteAxioms V) : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := ⟨fun φ hφ => by
  rcases hφ with (hφ | hφ) | hφ
  · exact (models_BST h).models_set hφ
  · exact (models_SEP h).models_set hφ
  · exact (models_REPL h).models_set hφ⟩

end OpenTuring.GateModel.Direct
