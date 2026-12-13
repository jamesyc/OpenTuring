module
public import OpenTuring.Theory.I0.DerivedMeasure
public import OpenTuring.Theory.I0.ReverseRank

/-! The measure on constructible subsets derived from a coded rank map. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Rank (cumulativeLevel)

open OpenTuring.SetTheory.Classes (ConstructiblePoint class_zf TransitiveClass)

namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Rank

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def rankDerivedMeasure (X g seed : V) : V :=
  sep (℘ X) (fun a => RelativeConstructible X a ∧ ∃ b, ⟨a,b⟩ₖ ∈ g ∧ seed ∈ b) (by
    have known := (relativeConstructible_defines (V := V)).to_definable
    have edge := (edge_defines (V := V)).to_definable
    definability)

theorem mem_rankDerivedMeasure (X g seed a : V) :
    a ∈ rankDerivedMeasure X g seed ↔
      a ⊆ X ∧ RelativeConstructible X a ∧ ∃ b, ⟨a,b⟩ₖ ∈ g ∧ seed ∈ b := by
  rw [rankDerivedMeasure, mem_sep_iff, mem_power_iff]

/-- The rank graph's images decide every constructible subset of its
fixed carrier at the seed. -/
theorem rank_derived_ultrafilter (γ : Ordinal V) {g seed : V}
    (fn : g ∈ cumulativeLevel γ.succ.succ.val ^ cumulativeLevel γ.succ.succ.val)
    (elementary : PreservesSatisfaction (cumulativeLevel γ.succ.succ.val) (cumulativeLevel γ.succ.succ.val) g)
    (seedIn : seed ∈ cumulativeLevel γ.succ.val) :
    ConstructibleUltrafilter (cumulativeLevel γ.succ.val)
      (rankDerivedMeasure (cumulativeLevel γ.succ.val) g seed) := by
  classical
  let X := cumulativeLevel γ.succ.val
  let D := cumulativeLevel γ.succ.succ.val
  let μ := rankDerivedMeasure X g seed
  have shape : D = ℘ X := OpenTuring.SetTheory.Rank.level_succ γ.succ
  have trans := OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ
  let P (a : V) (sub : a ⊆ X) : StagePoint D := ⟨a, shape.symm ▸ mem_power_iff.mpr sub⟩
  let C := P X (subset_refl X)
  let f := graphMap fn
  have fixed : f C = C := graphMap_fixes_previous_level γ fn elementary C.property
  let S : StagePoint D := ⟨seed, trans.transitive X C.property seed seedIn⟩
  have carrier : S.val ∈ (f C).val := fixed.symm ▸ seedIn
  have read (a : V) (sub : a ⊆ X) (known : RelativeConstructible X a) :
      a ∈ μ ↔ S.val ∈ (f (P a sub)).val := by
    rw [mem_rankDerivedMeasure]
    constructor
    · rintro ⟨_,_,b,entry,hit⟩
      have same := (exists_unique_of_mem_function fn a (P a sub).property).unique
        (graphMap_entry fn (P a sub)) entry
      exact same.symm ▸ hit
    · intro hit
      exact ⟨sub, known, _, graphMap_entry fn (P a sub), hit⟩
  refine ⟨(read X (subset_refl X) (base_in_class X)).mpr carrier, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨sub, known, _⟩ := (mem_rankDerivedMeasure X g seed a).mp ha
    refine ⟨sub, known, fun empty => ?_⟩
    let A := P a sub
    have law := graphMap_elementary fn elementary “a. ∀ x, ¬ x ∈ a” ![A]
    have emptyA : (∀ x : StagePoint D, x.val ∉ A.val) := by
      intro x hx
      change x.val ∈ a at hx
      exact not_mem_empty (empty ▸ hx)
    change (∀ x : StagePoint D, x.val ∉ A.val) ↔ (∀ x : StagePoint D, x.val ∉ (f A).val) at law
    have mapped := law.mp emptyA
    exact mapped S ((read a sub known).mp ha)
  · intro a ha b hb
    obtain ⟨sa, ka, _⟩ := (mem_rankDerivedMeasure X g seed a).mp ha
    obtain ⟨sb, kb, _⟩ := (mem_rankDerivedMeasure X g seed b).mp hb
    have sc : a ∩ b ⊆ X := fun x hx => sa x (mem_inter_iff.mp hx).1
    let A := P a sa
    let B := P b sb
    let H := P (a ∩ b) sc
    let form : SetTheorySemisentence 3 := “h a b. ∀ x, x ∈ h ↔ x ∈ a ∧ x ∈ b”
    have semantics (h a b : StagePoint D) : form.Evalb ![h,a,b] ↔ (∀ x : StagePoint D, x.val ∈ h.val ↔ x.val ∈ a.val ∧ x.val ∈ b.val) := by
      simp [form, -Subtype.forall]
      rfl
    have law := graphMap_elementary fn elementary form ![H,A,B]
    have inter : ∀ x : StagePoint D, x.val ∈ H.val ↔ x.val ∈ A.val ∧ x.val ∈ B.val := fun _ => mem_inter_iff
    have vec : graphMap fn ∘ (![H,A,B] : Fin 3 → StagePoint D) = ![f H,f A,f B] := by
      rw [Matrix.fun_eq_vec_three (graphMap fn ∘ _)]
      rfl
    rw [vec] at law
    rw [semantics, semantics] at law
    have mapped := law.mp inter
    exact ⟨a ∩ b, (read _ sc (class_inter ka kb)).mpr ((mapped S).mpr
      ⟨(read a sa ka).mp ha, (read b sb kb).mp hb⟩),
      fun _ hx => (mem_inter_iff.mp hx).1, fun _ hx => (mem_inter_iff.mp hx).2⟩
  · intro a ha b sub sb kb
    obtain ⟨sa, ka, _⟩ := (mem_rankDerivedMeasure X g seed a).mp ha
    let A := P a sa
    let B := P b sb
    let form : SetTheorySemisentence 2 := “a b. ∀ x, x ∈ a → x ∈ b”
    have semantics (a b : StagePoint D) : form.Evalb ![a,b] ↔ (∀ x : StagePoint D, x.val ∈ a.val → x.val ∈ b.val) := by
      simp [form, -Subtype.forall]
      rfl
    have law := graphMap_elementary fn elementary form ![A,B]
    have incl : ∀ x : StagePoint D, x.val ∈ A.val → x.val ∈ B.val := fun x => sub x.val
    have vec : graphMap fn ∘ (![A,B] : Fin 2 → StagePoint D) = ![f A,f B] := by
      rw [Matrix.fun_eq_vec_two (graphMap fn ∘ _)]
      rfl
    rw [vec] at law
    rw [semantics, semantics] at law
    have mapped := law.mp incl
    exact (read b sb kb).mpr (mapped S ((read a sa ka).mp ha))
  · intro a sa ka
    by_cases yes : a ∈ μ
    · exact .inl yes
    have diffSub : X \ a ⊆ X := fun x hx => (mem_sdiff_iff.mp hx).1
    let A := P a sa
    let H := P (X \ a) diffSub
    let form : SetTheorySemisentence 3 := “h c a. ∀ x, x ∈ h ↔ x ∈ c ∧ ¬ x ∈ a”
    have semantics (h c a : StagePoint D) : form.Evalb ![h,c,a] ↔ (∀ x : StagePoint D, x.val ∈ h.val ↔ x.val ∈ c.val ∧ x.val ∉ a.val) := by
      simp [form, -Subtype.forall]
      rfl
    have law := graphMap_elementary fn elementary form ![H,C,A]
    have diff : ∀ x : StagePoint D, x.val ∈ H.val ↔ x.val ∈ C.val ∧ x.val ∉ A.val := fun _ => mem_sdiff_iff
    have vec : graphMap fn ∘ (![H,C,A] : Fin 3 → StagePoint D) = ![f H,f C,f A] := by
      rw [Matrix.fun_eq_vec_three (graphMap fn ∘ _)]
      rfl
    rw [vec] at law
    rw [semantics, semantics] at law
    have mapped := law.mp diff
    let := class_zf X
    let c : ConstructiblePoint X := ⟨X, base_in_class X⟩
    let p : ConstructiblePoint X := ⟨a, ka⟩
    have diffKnown : RelativeConstructible X (X \ a) :=
      TransitiveClass.sdiff_val c p ▸ (c \ p).property
    refine .inr ⟨X \ a, (read _ diffSub diffKnown).mpr
      ((mapped S).mpr ⟨carrier, fun hit => yes ((read a sa ka).mpr hit)⟩), ?_⟩
    intro x hx
    exact mem_sdiff_iff.trans (and_iff_right hx)

end OpenTuring.Theory.I0
