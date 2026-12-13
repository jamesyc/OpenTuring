module
public import OpenTuring.SetTheory.Classes.RelativeConstructibleBounds

/-! Reflection of each ordinary first-order formula in a relative
constructible stage. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

namespace OpenTuring.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Recursion

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def BoundsSubformulas (X a b : V) : {n : Nat} → SetTheorySemisentence n → Prop
  | _, .rel .. | _, .nrel .. | _, .falsum | _, .verum => True
  | _, .and p q | _, .or p q => BoundsSubformulas X a b p ∧ BoundsSubformulas X a b q
  | _, .exs p => BoundsSubformulas X a b p ∧ WitnessBound X p a b
  | _, .all p => BoundsSubformulas X a b p ∧ WitnessBound X (∼p) a b

private theorem bounds_definable (X : V) {n : Nat} (φ : SetTheorySemisentence n) :
    ℒₛₑₜ-relation[V] (fun a b => BoundsSubformulas X a b φ) := by
  induction φ with
  | rel | nrel | falsum | verum => change ℒₛₑₜ-relation[V] (fun (_ _ : V) => True); definability
  | and _ _ hp hq | or _ _ hp hq => exact hp.and hq
  | exs p hp => exact hp.and (witnessBound_definable X p)
  | all p hp => exact hp.and (witnessBound_definable X (∼p))

private theorem extend_witness_bound {X a : V} {b c : Ordinal V} (larger : b ≤ c)
    {n : Nat} {p : SetTheorySemisentence (n + 1)} (bound : WitnessBound X p a (b : V)) :
    WitnessBound X p a (c : V) := by
  intro args valid hasWitness
  obtain ⟨y, inB, reads⟩ := bound args valid hasWitness
  exact ⟨y, stages_subset X larger y inB, reads⟩

private theorem extend_bounds (X a : V) {n : Nat} (φ : SetTheorySemisentence n) {b c : Ordinal V}
    (larger : b ≤ c) (bounds : BoundsSubformulas X a b φ) : BoundsSubformulas X a c φ := by
  induction φ with
  | rel | nrel | falsum | verum => trivial
  | and _ _ hp hq | or _ _ hp hq => exact ⟨hp bounds.1, hq bounds.2⟩
  | exs _ hp | all _ hp => exact ⟨hp bounds.1, extend_witness_bound larger bounds.2⟩

private theorem bounds_exist (X a : V) {n : Nat} (φ : SetTheorySemisentence n) :
    ∃ b : Ordinal V, BoundsSubformulas X a (b : V) φ := by
  have quantified {k : Nat} (p body : SetTheorySemisentence (k + 1))
      (h : ∃ b : Ordinal V, BoundsSubformulas X a b p) :
      ∃ b : Ordinal V, BoundsSubformulas X a b p ∧ WitnessBound X body a b := by
    obtain ⟨b, pb⟩ := h
    obtain ⟨c, qc⟩ := witnessBound_exists X a body
    exact ⟨max b c, extend_bounds X a p (le_max_left b c) pb,
      extend_witness_bound (le_max_right b c) qc⟩
  induction φ with
  | rel | nrel | falsum | verum => exact ⟨⊥, trivial⟩
  | and p q hp hq | or p q hp hq =>
    obtain ⟨b, pb⟩ := hp
    obtain ⟨c, qc⟩ := hq
    exact ⟨max b c, extend_bounds X a p (le_max_left b c) pb, extend_bounds X a q (le_max_right b c) qc⟩
  | exs p hp => exact quantified p p hp
  | all p hp => exact quantified p (∼p) hp

/-- The least stage above the current index that contains witnesses for
the formula's quantified subformulas, including universal counterexamples. -/
def LeastGrowth (X : V) {n : Nat} (φ : SetTheorySemisentence n) (a b : V) : Prop :=
  IsOrdinal b ∧ a ∈ b ∧ BoundsSubformulas X a b φ ∧
    ∀ c, IsOrdinal c → a ∈ c → BoundsSubformulas X a c φ → b ⊆ c

private theorem least_growth_definable (X : V) {n : Nat} (φ : SetTheorySemisentence n) :
    ℒₛₑₜ-relation[V] (LeastGrowth X φ) := by
  have bounds := bounds_definable X φ
  have ordinal : (ℒₛₑₜ).Definable (fun v : Fin 2 → V => IsOrdinal (v 1)) := by definability
  have growth : (ℒₛₑₜ).Definable (fun v : Fin 2 → V => v 0 ∈ v 1) := by definability
  have eligible : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => IsOrdinal (v 0) ∧ v 1 ∈ v 0) := by definability
  have available : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => BoundsSubformulas X (v 1) (v 0) φ) :=
    bounds.retraction ![1, 0]
  have least : (ℒₛₑₜ).Definable (fun v : Fin 3 → V => v 2 ⊆ v 0) := by definability
  have compared : ℒₛₑₜ-relation[V] (fun a b =>
      ∀ c, IsOrdinal c → a ∈ c → BoundsSubformulas X a c φ → b ⊆ c) :=
    Definable.all ((eligible.imp (available.imp least)).of_iff (fun _ => and_imp.symm))
  exact ordinal.and (growth.and (bounds.and compared))

private theorem least_growth_exists (X : V) (a : Ordinal V) {n : Nat} (φ : SetTheorySemisentence n) :
    ∃! b, LeastGrowth X φ a.val b := by
  let P (b : V) := a.val ∈ b ∧ BoundsSubformulas X a.val b φ
  have defined : ℒₛₑₜ-predicate[V] P := by
    let : ℒₛₑₜ-relation[V] (fun x y => BoundsSubformulas X x y φ) := bounds_definable X φ
    have fixed : ℒₛₑₜ-predicate[V] (fun b => BoundsSubformulas X a.val b φ) :=
      DefinableRel.comp (P := fun x y => BoundsSubformulas X x y φ)
        (DefinableFunction.const a.val) (DefinableFunction.projection 0)
    unfold P
    definability
  obtain ⟨c, adequate⟩ := bounds_exist X a.val φ
  let d := max a.succ c
  have larger : a < d := a.lt_succ.trans_le (le_max_left _ _)
  have ready : P d.val := ⟨larger, extend_bounds X a.val φ (le_max_right _ _) adequate⟩
  obtain ⟨b, hb, least⟩ := exists_minimal P defined ⟨d, ready⟩
  refine ⟨b, ⟨b.ordinal, hb.1, hb.2, fun e ordinal beyond bounded => least ordinal.toOrdinal ⟨beyond, bounded⟩⟩, ?_⟩
  intro e chosen
  exact subset_antisymm (chosen.2.2.2 b b.ordinal hb.1 hb.2)
    (least chosen.1.toOrdinal ⟨chosen.2.1, chosen.2.2.1⟩)

private theorem narrow_parameters (X : V) {n : Nat} (φ : SetTheorySemisentence n)
    {a b : Ordinal V} (earlier : a ≤ b) {c : V}
    (bounds : BoundsSubformulas X b.val c φ) : BoundsSubformulas X a.val c φ := by
  induction φ with
  | rel | nrel | falsum | verum => trivial
  | and _ _ hp hq | or _ _ hp hq => exact ⟨hp bounds.1, hq bounds.2⟩
  | exs _ hp | all _ hp =>
    refine ⟨hp bounds.1, fun args inside available => ?_⟩
    obtain ⟨seq, finite, bounded⟩ := (mem_tupleUniverse _ _).mp inside
    have larger : args ∈ tupleUniverse (relativeConstructibleStage X b.val) :=
      (mem_tupleUniverse _ _).mpr ⟨seq, finite, subset_trans bounded (stages_subset X earlier)⟩
    exact bounds.2 args larger available

/-- A definable monotone operation choosing the least reflection bound.
No choice principle in the object model is needed: the index is uniquely
determined as an ordinal. -/
theorem least_growth_function (X : V) {n : Nat} (φ : SetTheorySemisentence n) :
    ∃ next : V → V, (ℒₛₑₜ-function₁[V] next) ∧
      (∀ a : Ordinal V, LeastGrowth X φ a.val (next a.val)) ∧
      ∀ a b : Ordinal V, a ≤ b → next a.val ⊆ next b.val := by
  let R (x y : V) := (IsOrdinal x ∧ LeastGrowth X φ x y) ∨ (¬IsOrdinal x ∧ y = ∅)
  have unique (x : V) : ∃! y, R x y := by
    by_cases ord : IsOrdinal x
    · simpa [R, ord] using least_growth_exists X ord.toOrdinal φ
    · simp [R, ord, existsUnique_eq]
  let next (x : V) := Classical.choose! (unique x)
  have chosen (x y : V) : y = next x ↔ R x y := Classical.choose!_eq_iff_right (unique x)
  have nextDef : ℒₛₑₜ-function₁[V] next := by
    have graph : ℒₛₑₜ-relation[V] R := by
      have least := least_growth_definable X φ
      unfold R
      definability
    exact Definable.of_iff (graph.retraction ![1, 0]) (fun v => chosen (v 1) (v 0))
  have reads (a : Ordinal V) : LeastGrowth X φ a.val (next a.val) :=
    (((chosen a.val (next a.val)).mp rfl).resolve_right fun other => other.1 a.ordinal).2
  refine ⟨next, nextDef, reads, fun a b earlier => ?_⟩
  exact (reads a).2.2.2 _ (reads b).1
    (show a.val ∈ next b.val from lt_of_le_of_lt earlier
      (show b < (reads b).1.toOrdinal from (reads b).2.1))
    (narrow_parameters X φ earlier (reads b).2.2.1)

private theorem growth_iteration (X : V) (a : Ordinal V) {n : Nat} (φ : SetTheorySemisentence n) :
    ∃ r : V → V, (ℒₛₑₜ-function₁[V] r) ∧ r 0 = a.val ∧
      ∀ i ∈ (ω : V), IsOrdinal (r i) ∧ LeastGrowth X φ (r i) (r (succ i)) := by
  obtain ⟨next, nextDef, reads, _⟩ := least_growth_function X φ
  obtain ⟨r, defined, init, step⟩ := definable_iteration a.val next nextDef
  have grow (i : V) (hi : i ∈ (ω : V)) (ord : IsOrdinal (r i)) : LeastGrowth X φ (r i) (r (succ i)) := by
    rw [step i hi]
    exact reads ord.toOrdinal
  have ordered : ∀ i ∈ (ω : V), IsOrdinal (r i) := by
    apply naturalNumber_induction
    · definability
    · exact init.symm ▸ a.ordinal
    · exact fun i hi ih => (grow i hi ih).1
  exact ⟨r, defined, init, fun i hi => ⟨ordered i hi, grow i hi (ordered i hi)⟩⟩

private theorem reflecting_index (X : V) (a : Ordinal V) {n : Nat} (φ : SetTheorySemisentence n) :
    ∃ δ : Ordinal V, a < δ ∧ δ.val ≠ ∅ ∧ δ.val ≠ succ (⋃ˢ δ.val) ∧
      ∀ β < δ, ∃ b c : Ordinal V, β ≤ b ∧ c < δ ∧ BoundsSubformulas X b.val c.val φ := by
  obtain ⟨r, defined, init, grow⟩ := growth_iteration X a φ
  obtain ⟨indices, memIndices⟩ := replacement_exists (ω : V) r defined
  have indexed (i : V) (hi : i ∈ (ω : V)) : r i ∈ indices := (memIndices _).mpr ⟨i, hi, rfl⟩
  have ord : IsOrdinal (⋃ˢ indices) := IsOrdinal.sUnion fun e he => by
    obtain ⟨i, hi, rfl⟩ := (memIndices e).mp he
    exact (grow i hi).1
  let δ := ord.toOrdinal
  have within (i : V) (hi : i ∈ (ω : V)) : r i ∈ δ.val :=
    mem_sUnion_iff.mpr ⟨r (succ i), indexed _ (ω_succ_closed hi), (grow i hi).2.2.1⟩
  have initial : a < δ := Ordinal.lt_def.mpr (by simpa only [init] using within 0 zero_mem_ω)
  have cofinal (e : V) (below : e ∈ δ.val) : ∃ i ∈ (ω : V), e ∈ r i := by
    obtain ⟨d, hd, inside⟩ := mem_sUnion_iff.mp below
    obtain ⟨i, hi, rfl⟩ := (memIndices d).mp hd
    exact ⟨i, hi, inside⟩
  have nonzero : δ.val ≠ ∅ := fun empty => not_mem_empty (empty ▸ Ordinal.lt_def.mp initial)
  have limit : δ.val ≠ succ (⋃ˢ δ.val) := by
    intro eq
    obtain ⟨i, hi, prior⟩ := cofinal _ (eq.symm ▸ mem_succ_self (⋃ˢ δ.val))
    rcases mem_succ_iff.mp (eq ▸ within i hi) with same | earlier
    · exact mem_irrefl _ (same ▸ prior)
    · exact mem_irrefl _ ((grow i hi).1.toIsTransitive.transitive _ prior _ earlier)
  refine ⟨δ, initial, nonzero, limit, fun β below => ?_⟩
  obtain ⟨i, hi, before⟩ := cofinal β.val below
  let b := (grow i hi).1.toOrdinal
  let c := (grow i hi).2.1.toOrdinal
  exact ⟨b, c, le_of_lt before, within _ (ω_succ_closed hi), (grow i hi).2.2.2.1⟩

private theorem common_parameter_stage (X : V) {δ : Ordinal V} (seed : Ordinal V)
    (initial : seed < δ) (nonzero : δ.val ≠ ∅) (limit : δ.val ≠ succ (⋃ˢ δ.val))
    {n : Nat} (v : Fin n → RelativeStage X δ) :
    ∃ β : Ordinal V, β < δ ∧ ∀ i, (v i).val ∈ relativeConstructibleStage X β.val := by
  induction n with
  | zero => exact ⟨seed, initial, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨β, low, tail⟩ := ih (fun i => v i.succ)
    obtain ⟨γ, below, head⟩ := (mem_stage_limit X δ nonzero limit (v 0).val).mp (v 0).property
    let γ' := (IsOrdinal.of_mem below).toOrdinal
    refine ⟨max β γ', max_lt_iff.mpr ⟨low, below⟩, fun i => ?_⟩
    cases i using Fin.cases with
    | zero => exact stages_subset X (le_max_right β γ') _ head
    | succ i => exact stages_subset X (le_max_left β γ') _ (tail i)

private theorem stage_term {X : V} {a : Ordinal V} {n : Nat} (t : SetTheorySemiterm Empty n)
    (v : Fin n → RelativeStage X a) :
    includeStage X a (t.val v Empty.elim) = t.val (includeStage X a ∘ v) Empty.elim := by
  cases t with
  | bvar => rfl
  | fvar x => nomatch x
  | func f _ => nomatch f

private theorem stage_include_cons (X : V) (a : Ordinal V) {n : Nat}
    (y : RelativeStage X a) (v : Fin n → RelativeStage X a) :
    includeStage X a ∘ (y :> v) = (includeStage X a y :> includeStage X a ∘ v) := by
  simp only [Matrix.comp_vecCons'']

private theorem eval_of_bounds (X : V) (seed δ : Ordinal V) (initial : seed < δ)
    (nonzero : δ.val ≠ ∅) (limit : δ.val ≠ succ (⋃ˢ δ.val))
    {n : Nat} (φ : SetTheorySemisentence n)
    (cover : ∀ β < δ, ∃ a b : Ordinal V, β ≤ a ∧ b < δ ∧ BoundsSubformulas X a.val b.val φ)
    (v : Fin n → RelativeStage X δ) :
    φ.Evalb v ↔ φ.Evalb (includeStage X δ ∘ v) := by
  have restrictCover {k l : Nat} {p : SetTheorySemisentence k} {q : SetTheorySemisentence l}
      (source : ∀ β < δ, ∃ a b : Ordinal V, β ≤ a ∧ b < δ ∧ BoundsSubformulas X a.val b.val p)
      (transfer : ∀ a b, BoundsSubformulas X a b p → BoundsSubformulas X a b q) :
      ∀ β < δ, ∃ a b : Ordinal V, β ≤ a ∧ b < δ ∧ BoundsSubformulas X a.val b.val q := by
    intro β small
    obtain ⟨a,b,large,below,bounds⟩ := source β small
    exact ⟨a,b,large,below,transfer _ _ bounds⟩
  have witness {k : Nat} {p q : SetTheorySemisentence (k + 1)}
      (source : ∀ β < δ, ∃ a b : Ordinal V, β ≤ a ∧ b < δ ∧
        BoundsSubformulas X a.val b.val p ∧ WitnessBound X q a.val b.val)
      (args : Fin k → RelativeStage X δ)
      (found : ∃ y : ConstructiblePoint X, q.Evalb (y :> includeStage X δ ∘ args)) :
      ∃ y : RelativeStage X δ, q.Evalb (includeStage X δ y :> includeStage X δ ∘ args) := by
    obtain ⟨β, low, here⟩ := common_parameter_stage X seed initial nonzero limit args
    obtain ⟨a,b,large,below,_,bounds⟩ := source β low
    let params (i : Fin k) : RelativeStage X a := ⟨(args i).val, stages_subset X large _ (here i)⟩
    have same : includeStage X a ∘ params = includeStage X δ ∘ args := funext fun _ => Subtype.ext rfl
    obtain ⟨y, reads⟩ := witnesses_of_bound X a b q bounds params (same.symm ▸ found)
    let out : RelativeStage X δ := ⟨y.val, stages_subset X (le_of_lt below) _ y.property⟩
    have image : includeStage X b y = includeStage X δ out := Subtype.ext rfl
    exact ⟨out, image ▸ same ▸ reads⟩
  induction φ with
  | verum | falsum => rfl
  | rel r ts =>
    cases r with
    | eq =>
      change (ts 0).val v Empty.elim = (ts 1).val v Empty.elim ↔
        (ts 0).val (includeStage X δ ∘ v) Empty.elim = (ts 1).val (includeStage X δ ∘ v) Empty.elim
      rw [← stage_term, ← stage_term]
      exact ⟨congrArg (includeStage X δ), fun eq => Subtype.ext (congrArg (fun x : ConstructiblePoint X => x.val) eq)⟩
    | mem =>
      change _ ↔ (ts 0).val (includeStage X δ ∘ v) Empty.elim ∈ (ts 1).val (includeStage X δ ∘ v) Empty.elim
      rw [← stage_term, ← stage_term]
      rfl
  | nrel r ts =>
    change (¬ (Semiformula.rel r ts).Evalb v) ↔ ¬ (Semiformula.rel r ts).Evalb (includeStage X δ ∘ v)
    apply not_congr
    cases r with
    | eq =>
      change (ts 0).val v Empty.elim = (ts 1).val v Empty.elim ↔
        (ts 0).val (includeStage X δ ∘ v) Empty.elim = (ts 1).val (includeStage X δ ∘ v) Empty.elim
      rw [← stage_term, ← stage_term]
      exact ⟨congrArg (includeStage X δ), fun eq => Subtype.ext (congrArg (fun x : ConstructiblePoint X => x.val) eq)⟩
    | mem =>
      change _ ↔ (ts 0).val (includeStage X δ ∘ v) Empty.elim ∈ (ts 1).val (includeStage X δ ∘ v) Empty.elim
      rw [← stage_term, ← stage_term]
      rfl
  | and p q hp hq =>
    exact and_congr (hp (restrictCover cover fun _ _ h => h.1) v)
      (hq (restrictCover cover fun _ _ h => h.2) v)
  | or p q hp hq =>
    exact or_congr (hp (restrictCover cover fun _ _ h => h.1) v)
      (hq (restrictCover cover fun _ _ h => h.2) v)
  | exs p ih =>
    change (∃ y : RelativeStage X δ, p.Evalb (y :> v)) ↔
      ∃ y : ConstructiblePoint X, p.Evalb (y :> includeStage X δ ∘ v)
    have reads (y : RelativeStage X δ) := ih (restrictCover cover fun _ _ h => h.1) (y :> v)
    simp only [stage_include_cons] at reads
    exact ⟨fun ⟨y, h⟩ => ⟨includeStage X δ y, (reads y).mp h⟩, fun found => by
      obtain ⟨y, hy⟩ := witness cover v found
      exact ⟨y, (reads y).mpr hy⟩⟩
  | all p ih =>
    change (∀ y : RelativeStage X δ, p.Evalb (y :> v)) ↔
      ∀ y : ConstructiblePoint X, p.Evalb (y :> includeStage X δ ∘ v)
    have reads (y : RelativeStage X δ) := ih (restrictCover cover fun _ _ h => h.1) (y :> v)
    simp only [stage_include_cons] at reads
    refine ⟨fun h y => ?_, fun h y => (reads y).mpr (h (includeStage X δ y))⟩
    by_contra fails
    have found : ∃ y : ConstructiblePoint X, (∼p).Evalb (y :> includeStage X δ ∘ v) :=
      ⟨y, by simpa using fails⟩
    obtain ⟨z, hz⟩ := witness cover v found
    exact (show ¬p.Evalb (includeStage X δ z :> includeStage X δ ∘ v) by simpa using hz)
      ((reads z).mp (h z))

/-- A stage closed under the least growth bounds reflects the formula. -/
theorem eval_of_growth_closure (X : V) (seed δ : Ordinal V) (initial : seed < δ)
    {n : Nat} (φ : SetTheorySemisentence n)
    (closed : ∀ a : Ordinal V, a < δ → ∃ b : Ordinal V, b < δ ∧ LeastGrowth X φ a.val b.val)
    (v : Fin n → RelativeStage X δ) :
    φ.Evalb v ↔ φ.Evalb (includeStage X δ ∘ v) := by
  have nonzero : δ.val ≠ ∅ := fun eq => not_mem_empty (eq ▸ (show seed.val ∈ δ.val from initial))
  have limit : δ.val ≠ SetTheory.succ (⋃ˢ δ.val) := by
    intro eq
    have topIn : ⋃ˢ δ.val ∈ δ.val :=
      Eq.mpr (congrArg (fun b : V => ⋃ˢ δ.val ∈ b) eq) (mem_succ_self _)
    let top := (δ.ordinal.of_mem topIn).toOrdinal
    obtain ⟨b, below, grows⟩ := closed top topIn
    have inB : b.val ∈ SetTheory.succ (⋃ˢ δ.val) :=
      Eq.mp (congrArg (fun t : V => b.val ∈ t) eq) (show b.val ∈ δ.val from below)
    rcases mem_succ_iff.mp inB with same | before
    · exact mem_irrefl top.val (Eq.mp (congrArg (fun t : V => top.val ∈ t) same) grows.2.1)
    · exact mem_irrefl b.val (b.ordinal.toIsTransitive.transitive _ grows.2.1 _ before)
  apply eval_of_bounds X seed δ initial nonzero limit φ ?_ v
  intro a small
  obtain ⟨b, below, grows⟩ := closed a small
  exact ⟨a, b, le_rfl, below, grows.2.2.1⟩

/-- Every ordinary formula reflects to a stage above any given index. -/
theorem reflecting_stage (X : V) (a : Ordinal V) {n : Nat} (φ : SetTheorySemisentence n) :
    ∃ δ : Ordinal V, a < δ ∧ ∀ v : Fin n → RelativeStage X δ,
      φ.Evalb v ↔ φ.Evalb (includeStage X δ ∘ v) := by
  obtain ⟨δ, beyond, nonzero, limit, cofinal⟩ := reflecting_index X a φ
  exact ⟨δ, beyond, eval_of_bounds X a δ beyond nonzero limit φ cofinal⟩

end OpenTuring.SetTheory.Classes
