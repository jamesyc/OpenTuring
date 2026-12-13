module
public import OpenTuring.SetTheory.Classes.EndEmbeddingDefinitions
public import OpenTuring.SetTheory.Classes.RelativeConstructibleStages

/-! A bounded history transports constructible levels without assuming the ground image is definable. -/
@[expose] public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Coding.FormulaWords
namespace OpenTuring.SetTheory.MembershipEndEmbedding

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Graphs
open FFL.FirstOrder.Language
variable {V M : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (j : MembershipEndEmbedding V M)
local notation "f" => j.toEmbedding

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem map_transitive {A : V} (tr : IsTransitive A) : IsTransitive (f A) := by
  constructor
  intro u hu z hz
  obtain ⟨a,ha,rfl⟩ := (j.mem_image_iff u A).mp hu
  obtain ⟨b,hb,rfl⟩ := (j.mem_image_iff z a).mp hz
  exact (j.mem_iff _ _).mpr (tr.transitive _ ha _ hb)

/-- A bounded ground history allows the target model to induct on its
own ordinals without needing a definition of the full ground image. -/
theorem map_relative_stage
    (B : V) (tr : IsTransitive B) (α : Ordinal V) :
    f (relativeConstructibleStage B α.val) = relativeConstructibleStage (f B) (f α.val) := by
  let A := α.succ.val
  let F := relativeConstructibleStage B
  have defF : ℒₛₑₜ-function₁[V] F :=
    letI := (relativeConstructibleStage_defines (V := V)).to_definable
    DefinableFunction₂.comp (F := relativeConstructibleStage) (DefinableFunction.const B) (DefinableFunction.projection 0)
  let h := functionGraphOver A F defF
  have atH (i : V) (hi : i ∈ A) : (⟨i,F i⟩ₖ : V) ∈ h := (functionGraphOver_apply _ _ _ _ _).mpr ⟨hi,rfl⟩
  have fn : h ∈ range h ^ A := functionGraphOver_function _ _ _ _ (fun i hi => mem_range_of_kpair_mem (atH i hi))
  have seq : Seq (f h) := ⟨IsFunction.of_mem (j.map_function fn),f A,domain_eq_of_mem_function (j.map_function fn),
    j.map_ordinal A α.succ.ordinal⟩
  have read (i : V) (hi : i ∈ A) : znth (f h) (f i) = f (F i) :=
    seq.znth_eq_of_mem ((j.edge_iff h _ _).mpr (atH i hi))
  let P (d : M) := d ∈ f A → znth (f h) d = relativeConstructibleStage (f B) d
  have defP : ℒₛₑₜ-predicate[M] P := by
    letI := (relativeConstructibleStage_defines (V := M)).to_definable
    unfold P
    definability
  have all : ∀ d : Ordinal M, P d.val := by
    apply transfinite_induction P defP
    intro d earlier inA
    obtain ⟨a,ha,eq⟩ := (j.mem_image_iff d.val A).mp inA
    let β : Ordinal V := ⟨a,α.succ.ordinal.of_mem ha⟩
    have atEarlier (b : V) (hb : b ∈ a) : f (F b) = relativeConstructibleStage (f B) (f b) := by
      let γ : Ordinal V := ⟨b,β.ordinal.of_mem hb⟩
      let δ := (j.map_ordinal b γ.ordinal).toOrdinal
      have low : δ < d := by
        change f b ∈ d.val
        exact eq.symm ▸ (j.mem_iff b a).mpr hb
      have bIn := α.succ.ordinal.toIsTransitive.transitive a ha b hb
      exact (read b bIn).symm.trans (earlier δ low ((j.mem_iff _ _).mpr bIn))
    change znth (f h) d.val = relativeConstructibleStage (f B) d.val
    rw [eq,read a ha]
    by_cases zero : a = ∅
    · subst a
      change f (relativeConstructibleStage B ∅) = _
      rw [stage_zero_of_transitive tr,j.map_empty,stage_zero_of_transitive (j.map_transitive tr),j.map_insert]
    by_cases succ : a = SetTheory.succ (⋃ˢ a)
    · let b := (IsOrdinal.sUnion (fun i hi => β.ordinal.of_mem hi)).toOrdinal
      have before : b.val ∈ a := succ.symm ▸ mem_succ_self b.val
      have smaller := atEarlier b.val before
      change f (relativeConstructibleStage B a) = relativeConstructibleStage (f B) (f a)
      rw [show a = b.succ.val from succ,stage_successor,j.map_definableSubsets]
      change definableSubsets (f (F b.val)) = relativeConstructibleStage (f B) (f (SetTheory.succ b.val))
      rw [j.map_succ,smaller]
      exact (stage_successor (f B) (j.map_ordinal b.val b.ordinal).toOrdinal).symm
    · let δ := (j.map_ordinal a β.ordinal).toOrdinal
      have nz : f a ≠ ∅ := fun same => zero (j.toEmbedding.injective (same.trans j.map_empty.symm))
      have ns : f a ≠ SetTheory.succ (⋃ˢ f a) := by
        intro same
        rw [← j.map_sUnion,← j.map_succ] at same
        exact succ (j.toEmbedding.injective same)
      apply mem_ext_iff.mpr
      intro z
      rw [j.mem_image_iff]
      change _ ↔ z ∈ relativeConstructibleStage (f B) δ.val
      rw [mem_stage_limit (f B) δ nz ns]
      constructor
      · rintro ⟨x,hx,rfl⟩
        obtain ⟨b,hb,hit⟩ := (mem_stage_limit B β zero succ x).mp hx
        exact ⟨f b,(j.mem_iff b a).mpr hb,atEarlier b hb ▸ (j.mem_iff x (F b)).mpr hit⟩
      · rintro ⟨b,hb,hit⟩
        obtain ⟨c,hc,rfl⟩ := (j.mem_image_iff b a).mp hb
        rw [← atEarlier c hc] at hit
        obtain ⟨x,hx,rfl⟩ := (j.mem_image_iff _ _).mp hit
        exact ⟨x,(mem_stage_limit B β zero succ x).mpr ⟨c,hc,hx⟩,rfl⟩
  have aIn : α.val ∈ A := mem_succ_self α.val
  exact (read _ aIn).symm.trans (all (j.map_ordinal α.val α.ordinal).toOrdinal ((j.mem_iff _ _).mpr aIn))

theorem constructible_image {B : V} (tr : IsTransitive B)
    (ordinals : ∀ δ : Ordinal M, ∃ β : Ordinal V, f β.val = δ.val) (z : M) :
    RelativeConstructible (f B) z ↔ ∃ x : V, RelativeConstructible B x ∧ z = f x := by
  constructor
  · rintro ⟨d,hd,inside⟩
    obtain ⟨β,hβ⟩ := ordinals hd.toOrdinal
    change f β.val = d at hβ
    rw [← hβ,← j.map_relative_stage B tr β] at inside
    obtain ⟨x,hx,rfl⟩ := (j.mem_image_iff _ _).mp inside
    exact ⟨x,⟨β.val,β.ordinal,hx⟩,rfl⟩
  · rintro ⟨x,⟨b,hb,inside⟩,rfl⟩
    refine ⟨f b,j.map_ordinal b hb,?_⟩
    exact (j.map_relative_stage B tr hb.toOrdinal) ▸ (j.mem_iff _ _).mpr inside

end OpenTuring.SetTheory.MembershipEndEmbedding
