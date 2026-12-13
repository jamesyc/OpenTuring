module
public import OpenTuring.Theory.I0.Witness
public import OpenTuring.SetTheory.Classes.FoundationElementarity
public import OpenTuring.SetTheory.Rank.FoundationOmega

/-! The action of the ultrapower witness on ambient ordinals. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

attribute [local irreducible] MapAt

/-- Ordinal images are unique in the ambient model and remain ordinal. -/
theorem Witness.ordinal_image {height κ lower X U graph : V} (w : Witness height κ lower X U graph)
    (α : Ordinal V) : ∃! b, IsOrdinal b ∧ MapAt X U (α : V) b := by
  let a := α.succ
  let D := relativeConstructibleStage X (a : V)
  have inD : (α : V) ∈ D := ordinals_in_stage X a α (mem_succ_self _)
  obtain ⟨b, g, ordinal, _, _, map, coded⟩ := (stage_graphs X U).mp w.stages a a.ordinal
  let T := relativeConstructibleStage X b
  have preserves : PreservesSatisfaction D T g :=
    (preservesSatisfaction_defines.iff ![D, T, g]).mp coded
  obtain ⟨z, hz, entry⟩ := exists_of_mem_function map.1 α inD
  let args : Fin 1 → StagePoint D := ![⟨α, inD⟩]
  let images : Fin 1 → StagePoint T := ![⟨z, hz⟩]
  have reads (i : Fin 1) : ⟨(args i).val, (images i).val⟩ₖ ∈ g := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact entry
  have truth := (ordinal_in_transitive_iff (stages_transitive X a) (args 0)).mpr α.ordinal
  have ord := (ordinal_in_transitive_iff (stages_transitive X ordinal.toOrdinal) (images 0)).mp
    ((preserves.eval_iff IsOrdinal.dfn args images reads).mp truth)
  exact ⟨z, ⟨ord, (map.map_iff inD).mpr entry⟩,
    fun y hy => (map.map_unique inD).unique hy.2 ((map.map_iff inD).mpr entry)⟩

private theorem Witness.ordinal_stages {height κ lower X U graph : V} (w : Witness height κ lower X U graph)
    {n : Nat} (a : Fin n → Ordinal V) (b : Fin n → V) (mapped : ∀ i, MapAt X U (a i : V) (b i)) :
    ∃ D T : V, IsTransitive D ∧ IsTransitive T ∧
      ∃ (args : Fin n → StagePoint D) (images : Fin n → StagePoint T),
        (∀ i, (args i).val = (a i : V)) ∧ (∀ i, (images i).val = b i) ∧
        ∀ φ : SetTheorySemisentence n, φ.Evalb args ↔ φ.Evalb images := by
  let bound := (Finset.univ.sup a).succ
  let D := relativeConstructibleStage X (bound : V)
  have inD (i : Fin n) : (a i : V) ∈ D := by
    have le : a i ≤ Finset.univ.sup a := Finset.le_sup (Finset.mem_univ i)
    exact ordinals_in_stage X bound (a i) (Ordinal.lt_def.mp (le.trans_lt (Finset.univ.sup a).lt_succ))
  obtain ⟨t, g, ordinal, _, _, map, coded⟩ := (stage_graphs X U).mp w.stages bound bound.ordinal
  let T := relativeConstructibleStage X t
  have preserves : PreservesSatisfaction D T g :=
    (preservesSatisfaction_defines.iff ![D, T, g]).mp coded
  have entries (i : Fin n) := (map.map_iff (inD i)).mp (mapped i)
  let args (i : Fin n) : StagePoint D := ⟨a i, inD i⟩
  let images (i : Fin n) : StagePoint T := ⟨b i, (mem_of_mem_functions map.1 (entries i)).2⟩
  exact ⟨D, T, stages_transitive X bound, stages_transitive X ordinal.toOrdinal, args, images,
    fun _ => rfl, fun _ => rfl, fun φ => preserves.eval_iff φ args images entries⟩

/-- The ordinal action preserves and reflects strict order. -/
theorem Witness.ordinal_lt_iff {height κ lower X U graph : V} (w : Witness height κ lower X U graph)
    {α β : Ordinal V} {i j : V} (first : MapAt X U (α : V) i) (second : MapAt X U (β : V) j) :
    α < β ↔ i ∈ j := by
  have mapped (k : Fin 2) : MapAt X U ((![α, β] : Fin 2 → Ordinal V) k : V) (![i, j] k) := by
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · exact first
    · exact second
  obtain ⟨D, T, _, _, args, images, readA, readB, elementary⟩ := w.ordinal_stages ![α, β] ![i, j] mapped
  have law := elementary “x y. x ∈ y”
  change (args 0).val ∈ (args 1).val ↔ (images 0).val ∈ (images 1).val at law
  rw [Ordinal.lt_def]
  simpa [readA, readB] using law

/-- The ultrapower map fixes the least nonzero limit ordinal. -/
theorem Witness.fixes_omega {height κ lower X U graph : V} (w : Witness height κ lower X U graph) :
    MapAt X U (ω : V) ω := by
  obtain ⟨y, ⟨ord, entry⟩, _⟩ := w.ordinal_image (Ordinal.ω : Ordinal V)
  have mapped (i : Fin 1) : MapAt X U ((![Ordinal.ω] : Fin 1 → Ordinal V) i : V) (![y] i) := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact entry
  obtain ⟨D, T, transD, transT, args, images, readA, readB, elementary⟩ :=
    w.ordinal_stages ![Ordinal.ω] ![y] mapped
  have argsEq : args = ![args 0] := funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  have imagesEq : images = ![images 0] := funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl
  have law := elementary OpenTuring.SetTheory.Rank.leastLimitDef
  rw [argsEq, imagesEq,
    OpenTuring.SetTheory.Rank.leastLimit_stage_iff transD _ (show IsOrdinal (args 0).val from readA 0 ▸ IsOrdinal.ω),
    OpenTuring.SetTheory.Rank.leastLimit_stage_iff transT _ (show IsOrdinal (images 0).val from readB 0 ▸ ord)] at law
  have eq : y = (ω : V) := by
    exact (readB 0).symm.trans (law.mp (readA 0))
  exact (congrArg (MapAt X U (ω : V)) eq).mp entry

private def ordinalSuccessorDef : SetTheorySemisentence 2 :=
  “x y. x ∈ y ∧ (∀ i ∈ x, i ∈ y) ∧ (∀ i ∈ y, i = x ∨ i ∈ x)”

private theorem successor_stage {D : V} (trans : IsTransitive D) (x y : StagePoint D) :
    ordinalSuccessorDef.Evalb ![x, y] ↔ y.val = succ x.val := by
  simp [ordinalSuccessorDef]
  rw [show y.val = succ x.val ↔ ∀ i : V, i ∈ y.val ↔ i = x.val ∨ i ∈ x.val from by
    rw [mem_ext_iff]
    simp only [mem_succ_iff]]
  constructor
  · rintro ⟨inside, sub, bound⟩ i
    exact ⟨fun hi => (bound i (trans.transitive _ y.property _ hi) hi).imp_left (congrArg Subtype.val),
      fun hi => hi.elim (fun h => h.symm ▸ inside) (fun hx => sub i (trans.transitive _ x.property _ hx) hx)⟩
  · intro agrees
    exact ⟨(agrees _).mpr (.inl rfl), fun i _ hi => (agrees i).mpr (.inr hi),
      fun i _ hi => ((agrees i).mp hi).imp_left Subtype.ext⟩

/-- The ordinal action commutes with the internal successor operation. -/
theorem Witness.maps_succ {height κ lower X U graph : V} (w : Witness height κ lower X U graph)
    {α : Ordinal V} {z : V} (mapped : MapAt X U (α : V) z) :
    MapAt X U (α.succ : V) (succ z) := by
  obtain ⟨y, ⟨_, entry⟩, _⟩ := w.ordinal_image α.succ
  have image (i : Fin 2) : MapAt X U ((![α, α.succ] : Fin 2 → Ordinal V) i : V) (![z, y] i) := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · exact mapped
    · exact entry
  obtain ⟨D, T, transD, transT, args, images, readA, readB, elementary⟩ :=
    w.ordinal_stages ![α, α.succ] ![z, y] image
  have argsEq : args = ![args 0, args 1] := funext fun i => by
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
  have imagesEq : images = ![images 0, images 1] := funext fun i => by
    exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => k.elim0) j) i
  have law := elementary ordinalSuccessorDef
  rw [argsEq, imagesEq, successor_stage transD, successor_stage transT, readA, readA, readB, readB] at law
  exact (congrArg (MapAt X U (α.succ : V)) (law.mp rfl)).mp entry

private theorem empty_stage {D : V} (trans : IsTransitive D) (x : StagePoint D) :
    (“x. ∀ i, ¬ i ∈ x” : SetTheorySemisentence 1).Evalb ![x] ↔ x.val = ∅ := by
  simp [mem_ext_iff]
  exact ⟨fun h i hi => h i (trans.transitive _ x.property _ hi) hi, fun h i _ hi => h i hi⟩

/-- The ultrapower map fixes the model's natural numbers pointwise. -/
theorem Witness.fixes_naturals {height κ lower X U graph : V} (w : Witness height κ lower X U graph) :
    ∀ n ∈ (ω : V), MapAt X U n n := by
  have read := map_at_definable X U
  apply naturalNumber_induction (P := fun n => MapAt X U n n) (by definability)
  · obtain ⟨y, ⟨_, entry⟩, _⟩ := w.ordinal_image (⊥ : Ordinal V)
    have mapped (i : Fin 1) : MapAt X U ((![⊥] : Fin 1 → Ordinal V) i : V) (![y] i) := by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      exact entry
    obtain ⟨D, T, transD, transT, args, images, readA, readB, elementary⟩ :=
      w.ordinal_stages ![⊥] ![y] mapped
    have argsEq : args = ![args 0] := funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
    have imagesEq : images = ![images 0] := funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl
    have law := elementary “x. ∀ i, ¬ i ∈ x”
    rw [argsEq, imagesEq, empty_stage transD, empty_stage transT, readA, readB] at law
    exact (congrArg (MapAt X U (0 : V)) (law.mp rfl)).mp entry
  · intro n hn ih
    exact w.maps_succ (α := (IsOrdinal.nat hn).toOrdinal) ih

/-- The witness height strictly exceeds the ambient model's ω. -/
theorem Witness.omega_below_height {height κ lower X U graph : V} (w : Witness height κ lower X U graph) :
    (ω : V) ∈ height := by
  let : IsOrdinal κ := w.criticalOrdinal
  let : IsOrdinal height := w.heightOrdinal
  rcases IsOrdinal.mem_trichotomy (α := κ) (β := (ω : V)) with below | eq | above
  · exact (w.movesCritical (w.fixes_naturals κ below)).elim
  · exact (w.movesCritical (eq.symm ▸ w.fixes_omega)).elim
  · exact w.heightOrdinal.toIsTransitive.transitive _ w.below _ above

/-- An ordinal is no larger than its image. -/
theorem Witness.ordinal_le_image {height κ lower X U graph : V} (w : Witness height κ lower X U graph)
    (α β : Ordinal V) (mapped : MapAt X U (α : V) (β : V)) : α ≤ β := by
  let P (x : V) := ∀ y : V, IsOrdinal y → MapAt X U x y → x ⊆ y
  have define : ℒₛₑₜ-predicate[V] P := by
    have edge := map_at_definable X U
    unfold P
    definability
  suffices ∀ a : Ordinal V, P a.val from this α β β.ordinal mapped
  apply transfinite_induction P define
  intro a before b bOrd image z hz
  let c := (IsOrdinal.of_mem hz).toOrdinal
  obtain ⟨d, ⟨dOrd, entry⟩, _⟩ := w.ordinal_image c
  have above : d ∈ b := (w.ordinal_lt_iff entry image).mp (show c < a from hz)
  have included : z ⊆ d := before c hz d dOrd entry
  let : IsOrdinal z := c.ordinal
  let : IsOrdinal d := dOrd
  rcases IsOrdinal.subset_iff.mp included with eq | smaller
  · exact eq.symm ▸ above
  · exact bOrd.transitive d above z smaller

/-- The critical ordinal is mapped strictly upward, below the fixed height. -/
theorem Witness.critical_rises {height κ lower X U graph : V} (w : Witness height κ lower X U graph) :
    ∃ b ∈ height, κ ∈ b ∧ IsOrdinal b ∧ MapAt X U κ b := by
  obtain ⟨b, ⟨ord, mapped⟩, _⟩ := w.ordinal_image w.criticalOrdinal.toOrdinal
  have inside := (w.ordinal_lt_iff mapped w.fixesHeight).mp (show w.criticalOrdinal.toOrdinal < w.heightOrdinal.toOrdinal from w.below)
  refine ⟨b, inside, ?_, ord, mapped⟩
  let : IsOrdinal κ := w.criticalOrdinal
  let : IsOrdinal b := ord
  rcases IsOrdinal.mem_trichotomy (α := κ) (β := b) with rises | fixed | falls
  · exact rises
  · exact (w.movesCritical (fixed ▸ mapped)).elim
  · have bFixed := w.fixesBelow b falls
    have loop : b ∈ b :=
      (w.ordinal_lt_iff (α := ord.toOrdinal) (β := w.criticalOrdinal.toOrdinal) bFixed mapped).mp falls
    exact (mem_irrefl b loop).elim

end OpenTuring.Theory.I0
