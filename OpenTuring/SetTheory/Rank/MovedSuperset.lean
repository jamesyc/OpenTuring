module
public import OpenTuring.SetTheory.Rank.MovedSupersetCore
public import OpenTuring.SetTheory.Rank.FoundationRankMap
public import OpenTuring.SetTheory.Rank.OrdinalCases

/-! Moved subsets near the top of a double-successor rank. -/
public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation
namespace OpenTuring.SetTheory.Rank
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem eval_mem {D : V} (a b : StagePoint D) :
    (“a b. a ∈ b” : SetTheorySemisentence 2).Evalb ![a,b] ↔ a.val ∈ b.val := by
  simp
  rfl

private def updateFormula (remove : Bool) : SetTheorySemisentence 3 :=
  if remove then “out A x. ∀ z, z ∈ out ↔ (z ∈ A ∧ z ≠ x)”
  else “out A x. ∀ z, z ∈ out ↔ (z = x ∨ z ∈ A)”

private theorem eval_update {D : V} (trans : IsTransitive D) (remove : Bool) (out A x : StagePoint D) :
    (updateFormula remove).Evalb ![out,A,x] ↔
      out.val = if remove then A.val \ {x.val} else insert x.val A.val := by
  classical
  have convert (P : V → Prop) (inside : ∀ z, P z → z ∈ D) :
      (∀ z ∈ D, z ∈ out.val ↔ P z) ↔ (∀ z, z ∈ out.val ↔ P z) :=
    ⟨fun law z => ⟨fun hz => (law z (trans.transitive _ out.property z hz)).mp hz,
      fun hz => (law z (inside z hz)).mpr hz⟩, fun law z _ => law z⟩
  cases remove
  · rw [mem_ext_iff (x := out.val)]
    simp [updateFormula, ← Semiformula.Evalb.eq_1, mem_insert, Subtype.ext_iff]
    change (∀ z ∈ D, z ∈ out.val ↔ z = x.val ∨ z ∈ A.val) ↔ _
    exact convert _ (fun z hz => hz.elim (fun eq => eq.symm ▸ x.property)
      (trans.transitive _ A.property z))
  · rw [mem_ext_iff (x := out.val)]
    simp [updateFormula, ← Semiformula.Evalb.eq_1, mem_sdiff_iff, Subtype.ext_iff]
    change (∀ z ∈ D, z ∈ out.val ↔ z ∈ A.val ∧ z ≠ x.val) ↔ _
    exact convert _ (fun z hz => trans.transitive _ A.property z hz.1)

private theorem preserves_mem {D g : V} (fn : g ∈ D ^ D) (preserves : PreservesSatisfaction D D g)
    (a b : StagePoint D) :
    a.val ∈ b.val ↔ (graphMap fn a).val ∈ (graphMap fn b).val := by
  let f := graphMap fn
  have shape : f ∘ (![a,b] : Fin 2 → StagePoint D) = ![f a, f b] := by
    funext i
    have inside : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases inside i with rfl | rfl <;> rfl
  have law := graphMap_elementary fn preserves (“a b. a ∈ b” : SetTheorySemisentence 2) ![a,b]
  rw [show graphMap fn ∘ (![a,b] : Fin 2 → StagePoint D) = _ from shape] at law
  exact (eval_mem a b).symm.trans (law.trans (eval_mem (f a) (f b)))

private theorem preserves_update {D g : V} (fn : g ∈ D ^ D) (preserves : PreservesSatisfaction D D g)
    (trans : IsTransitive D) (remove : Bool) (out A x : StagePoint D)
    (shape : out.val = if remove then A.val \ {x.val} else insert x.val A.val) :
    (graphMap fn out).val = if remove then (graphMap fn A).val \ {(graphMap fn x).val}
      else insert (graphMap fn x).val (graphMap fn A).val := by
  let f := graphMap fn
  have env : f ∘ (![out,A,x] : Fin 3 → StagePoint D) = ![f out,f A,f x] := by
    funext i
    have inside : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases inside i with rfl | rfl | rfl <;> rfl
  have law := graphMap_elementary fn preserves (updateFormula remove) ![out,A,x]
  rw [show graphMap fn ∘ (![out,A,x] : Fin 3 → StagePoint D) = _ from env] at law
  exact (eval_update trans remove (f out) (f A) (f x)).mp
    (law.mp ((eval_update trans remove out A x).mpr shape))

/-- Every nontrivial elementary map at a double-successor level has a
moved point containing the level at the base ordinal. -/
theorem exists_moved_superset_of_rank_embedding (γ : Ordinal V) {g : V}
    (fn : g ∈ cumulativeLevel (γ.succ.succ : V) ^ cumulativeLevel (γ.succ.succ : V))
    (preserves : PreservesSatisfaction (cumulativeLevel (γ.succ.succ : V))
      (cumulativeLevel (γ.succ.succ : V)) g)
    (moves : ∃ p ∈ cumulativeLevel (γ.succ.succ : V), ⟨p, p⟩ₖ ∉ g) :
    ∃ p ∈ cumulativeLevel (γ.succ.succ : V), ⟨p,p⟩ₖ ∉ g ∧
      cumulativeLevel (γ : V) ⊆ p := by
  let D := cumulativeLevel (γ.succ.succ : V)
  let R := cumulativeLevel (γ.succ : V)
  let f := graphMap fn
  have transitive : IsTransitive D := level_transitive γ.succ.succ
  have DPower : D = ℘ R := level_succ γ.succ
  have rIn : R ∈ D := DPower.symm ▸ self_mem_power R
  have fixed := graphMap_fixes_previous_level γ fn preserves rIn
  have fixesPowerBase (out A : StagePoint D) (power : A.val = ℘ out.val) (fixedA : f A = A) :
      f out = out := by
    have union : out.val = ⋃ˢ A.val := by rw [power, union_powerset]
    exact graphMap_fixes_union transitive fn preserves out A union fixedA
  obtain ⟨p, pd, noLoop⟩ := moves
  let pt : StagePoint D := ⟨p, pd⟩
  have nontrivial : ∃ p, f p ≠ p :=
    ⟨pt, fun eq => noLoop ((graphMap_entry_iff fn pt pt).mpr eq.symm)⟩
  obtain ⟨q, moved, covers⟩ := exists_moved_superset_of_local_rank_map γ f rIn fixed
    (preserves_mem fn preserves) fixesPowerBase
    (preserves_update fn preserves transitive true)
    (preserves_update fn preserves transitive false) nontrivial
  exact ⟨q.val, q.property, fun loop => moved ((graphMap_entry_iff fn q q).mp loop).symm, covers⟩

end OpenTuring.SetTheory.Rank
