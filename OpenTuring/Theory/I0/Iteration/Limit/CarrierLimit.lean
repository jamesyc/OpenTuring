module
public import OpenTuring.SetTheory.Graphs.DefinableGraphs
public import OpenTuring.SetTheory.Recursion.FoundationIteration
public import OpenTuring.SetTheory.Collapse.Mostowski

public section


open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs (value_of_entry functionGraphOver functionGraphOver_apply functionGraphOver_function)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Time-dependent recursion runs on pairs of the current time and
value. The clock and recursion equations are internal to the model. -/
private theorem iteration_with_index (seed : V) (action : V → V → V)
    (defined : ℒₛₑₜ-function₂[V] action) :
    ∃ f : V → V, (ℒₛₑₜ-function₁[V] f) ∧ f 0 = seed ∧
      ∀ n ∈ (ω : V), f (SetTheory.succ n) = action n (f n) := by
  let step (p : V) := (⟨SetTheory.succ (kpair.π₁ p), action (kpair.π₁ p) (kpair.π₂ p)⟩ₖ : V)
  have stepDef : ℒₛₑₜ-function₁[V] step := by
    letI := defined
    unfold step
    definability
  obtain ⟨r, defR, init, next⟩ := OpenTuring.SetTheory.Recursion.definable_iteration (⟨(0 : V), seed⟩ₖ : V) step stepDef
  have clock : ∀ n ∈ (ω : V), kpair.π₁ (r n) = n := by
    let P (n : V) := kpair.π₁ (r n) = n
    have defP : ℒₛₑₜ-predicate[V] P := by
      letI := defR
      unfold P
      definability
    apply naturalNumber_induction P defP
    · change kpair.π₁ (r 0) = (0 : V)
      rw [init, kpair.π₁_kpair]
    · intro n hn before
      change kpair.π₁ (r n) = n at before
      change kpair.π₁ (r (SetTheory.succ n)) = SetTheory.succ n
      simp only [next n hn, step, kpair.π₁_kpair, before]
  let f (n : V) := kpair.π₂ (r n)
  have defF : ℒₛₑₜ-function₁[V] f := by
    letI := defR
    unfold f
    definability
  refine ⟨f, defF, ?_, fun n hn => ?_⟩
  · simp only [f, init, kpair.π₂_kpair]
  · simp only [f, next n hn, step, kpair.π₂_kpair, clock n hn]

/-- A trace of the carrier system, constant until its starting time
and thereafter advanced by the corresponding carrier graph. -/
structure CarrierRun (X maps start initial trace : V) : Prop where
  sequence : Seq trace
  length : lh trace = (ω : V)
  inCarrier : range trace ⊆ X
  first : znth trace 0 = initial
  before : ∀ n ∈ (ω : V), ¬ start ⊆ n → znth trace (SetTheory.succ n) = znth trace n
  after : ∀ n ∈ (ω : V), start ⊆ n →
    znth trace (SetTheory.succ n) = value (znth maps n) (znth trace n)

def carrierRunDef : SetTheorySemisentence 5 :=
  “C maps start initial trace. :Seq trace ∧ ∃ N z ran,
    !isω N ∧ !isEmpty z ∧ !lh.dfn N trace ∧ !range.dfn ran trace ∧ !isSubsetOf ran C ∧
    !znth.dfn initial trace z ∧ ∀ i ∈ N, ∃ j x y step next,
      !succ.dfn j i ∧ !znth.dfn x trace i ∧ !znth.dfn y trace j ∧
      !znth.dfn step maps i ∧ !value.dfn next step x ∧
      (¬!isSubsetOf start i → y = x) ∧ (!isSubsetOf start i → y = next)”

theorem carrierRun_defines :
    Defined (fun v : Fin 5 → V => CarrierRun (v 0) (v 1) (v 2) (v 3) (v 4)) carrierRunDef := by
  refine .mk fun v => ?_
  have empty : Defined (fun e : Fin 1 → V => e 0 = ∅) isEmpty :=
    .mk fun e => by simpa [isEmpty, SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := e 0))
  have laws : carrierRunDef.Evalb v ↔
      Seq (v 4) ∧ lh (v 4) = (ω : V) ∧ range (v 4) ⊆ v 0 ∧ znth (v 4) 0 = v 3 ∧
        ∀ n ∈ (ω : V), (¬v 2 ⊆ n → znth (v 4) (SetTheory.succ n) = znth (v 4) n) ∧
          (v 2 ⊆ n → znth (v 4) (SetTheory.succ n) = value (znth (v 1) n) (znth (v 4) n)) := by
    simp [carrierRunDef, seq.defined.iff, ω.defined.iff, empty.iff, lh.defined.iff,
      range.defined.iff, isSubsetOf, subset_def, znth.defined.iff, succ.defined.iff, value.defined.iff,
      zero_def, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const, eq_comm]
  exact laws.trans ⟨fun ⟨a, b, c, d, steps⟩ =>
    ⟨a, b, c, d, fun n hn => (steps n hn).1, fun n hn => (steps n hn).2⟩,
    fun h => ⟨h.sequence, h.length, h.inCarrier, h.first, fun n hn => ⟨h.before n hn, h.after n hn⟩⟩⟩

theorem carrierRun_definable_with_maps (X : V) : ℒₛₑₜ-relation₄[V] (CarrierRun X) := by
  let writes (maps start initial trace : V) :=
    Seq trace ∧ lh trace = (ω : V) ∧ range trace ⊆ X ∧ znth trace 0 = initial ∧
      (∀ n ∈ (ω : V), ¬ start ⊆ n → znth trace (SetTheory.succ n) = znth trace n) ∧
      ∀ n ∈ (ω : V), start ⊆ n → znth trace (SetTheory.succ n) = value (znth maps n) (znth trace n)
  have reading : ℒₛₑₜ-relation₄[V] writes := by unfold writes; definability
  exact reading.of_iff fun v => ⟨fun h => ⟨h.sequence, h.length, h.inCarrier, h.first, h.before, h.after⟩,
    fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

theorem CarrierRun.value_mem {X maps start initial trace : V} (r : CarrierRun X maps start initial trace)
    {n : V} (hn : n ∈ (ω : V)) : znth trace n ∈ X :=
  r.inCarrier _ (mem_range_of_kpair_mem (r.sequence.znth (r.length.symm ▸ hn)))

theorem carrierRun_exists_from {X maps start initial : V} (initialIn : initial ∈ X)
    (mapFunctions : ∀ n ∈ (ω : V), start ⊆ n → znth maps n ∈ X ^ X) :
    ∃ trace, CarrierRun X maps start initial trace := by
  classical
  let action (n a : V) := if start ⊆ n then value (znth maps n) a else a
  have defAction : ℒₛₑₜ-function₂[V] action := by
    let law (y n a : V) := (start ⊆ n ∧ y = value (znth maps n) a) ∨ (¬ start ⊆ n ∧ y = a)
    have described : ℒₛₑₜ-relation₃[V] law := by unfold law; definability
    exact described.of_iff fun v => by
      by_cases h : start ⊆ v 1 <;> simp [action, law, h]
  obtain ⟨f, defF, init, next⟩ := iteration_with_index initial action defAction
  have bounded : ∀ n ∈ (ω : V), f n ∈ X := by
    let P (n : V) := f n ∈ X
    have defP : ℒₛₑₜ-predicate[V] P := by
      letI := defF
      unfold P
      definability
    apply naturalNumber_induction P defP
    · change f 0 ∈ X
      rwa [init]
    · intro n hn earlier
      change f (SetTheory.succ n) ∈ X
      rw [next n hn]
      by_cases step : start ⊆ n
      · obtain ⟨y, hy, edge⟩ := exists_of_mem_function (mapFunctions n hn step) (f n) earlier
        letI := IsFunction.of_mem (mapFunctions n hn step)
        simpa only [action, ite_eq_left step, value_of_entry edge] using hy
      · simpa only [action, ite_eq_right step] using earlier
  let trace := functionGraphOver (ω : V) f defF
  have fn : trace ∈ X ^ (ω : V) := functionGraphOver_function _ _ _ _ bounded
  have domain := domain_eq_of_mem_function fn
  have seq : Seq trace := ⟨IsFunction.of_mem fn, ω, domain, inferInstance⟩
  have reads (n : V) (hn : n ∈ (ω : V)) : znth trace n = f n :=
    seq.znth_eq_of_mem ((functionGraphOver_apply _ _ _ _ _).mpr ⟨hn, rfl⟩)
  refine ⟨trace, seq, seq.lh_eq_of domain, ?_, (reads 0 zero_mem_ω).trans init, ?_, ?_⟩
  · intro a ha
    obtain ⟨n, edge⟩ := mem_range_iff.mp ha
    exact (mem_of_mem_functions fn edge).2
  · intro n hn earlier
    rw [reads _ (ω_succ_closed hn), reads n hn, next n hn]
    simp only [action, ite_eq_right earlier]
  · intro n hn later
    rw [reads _ (ω_succ_closed hn), reads n hn, next n hn]
    simp only [action, ite_eq_left later]

theorem carrierRun_exists {X maps start initial : V} (initialIn : initial ∈ X)
    (mapFunctions : ∀ n ∈ (ω : V), znth maps n ∈ X ^ X) :
    ∃ trace, CarrierRun X maps start initial trace :=
  carrierRun_exists_from initialIn fun n hn _ => mapFunctions n hn

theorem CarrierRun.unique {X maps start initial f g : V}
    (first : CarrierRun X maps start initial f) (second : CarrierRun X maps start initial g) : f = g := by
  let P (n : V) := znth f n = znth g n
  have same : ∀ n ∈ (ω : V), P n := by
    apply naturalNumber_induction P (by unfold P; definability)
    · exact first.first.trans second.first.symm
    · intro n hn prior
      change znth f (SetTheory.succ n) = znth g (SetTheory.succ n)
      by_cases h : start ⊆ n
      · rw [first.after n hn h, second.after n hn h]
        exact congrArg (value (znth maps n)) prior
      · rw [first.before n hn h, second.before n hn h]
        exact prior
  apply first.sequence.lh_ext second.sequence (first.length.trans second.length.symm)
  intro n a b atA atB
  have hn : n ∈ (ω : V) := first.length ▸ first.sequence.lt_lh_of_mem atA
  exact (first.sequence.znth_eq_of_mem atA).symm.trans
    ((same n hn).trans (second.sequence.znth_eq_of_mem atB))

theorem CarrierRun.at_start {X maps start initial f : V} (r : CarrierRun X maps start initial f)
    (startNat : start ∈ (ω : V)) : znth f start = initial := by
  let P (n : V) := n ⊆ start → znth f n = initial
  have every : ∀ n ∈ (ω : V), P n := by
    apply naturalNumber_induction P (by unfold P; definability)
    · exact fun _ => r.first
    · intro n hn earlier bounded
      have sub : n ⊆ start := subset_trans (fun _ h => mem_succ_iff.mpr (.inr h)) bounded
      have notYet : ¬start ⊆ n := fun h => mem_irrefl n (h n (bounded n (mem_succ_self n)))
      exact (r.before n hn notYet).trans (earlier sub)
  exact every start startNat (subset_refl start)

theorem common_time {a b : V} (ha : a ∈ (ω : V)) (hb : b ∈ (ω : V)) :
    ∃ c ∈ (ω : V), a ⊆ c ∧ b ⊆ c := by
  rcases le_total (IsOrdinal.nat ha).toOrdinal (IsOrdinal.nat hb).toOrdinal with earlier | earlier
  · exact ⟨b, hb, earlier, subset_refl b⟩
  · exact ⟨a, ha, subset_refl a, earlier⟩

theorem natural_below_successor {a n : V} (ha : a ∈ (ω : V)) (hn : n ∈ (ω : V))
    (below : a ⊆ SetTheory.succ n) : a = SetTheory.succ n ∨ a ⊆ n := by
  let α := (IsOrdinal.nat ha).toOrdinal
  let β := (IsOrdinal.nat hn).toOrdinal
  rcases eq_or_lt_of_le (show α ≤ β.succ from below) with equal | before
  · exact .inl (congrArg Ordinal.val equal)
  · rcases mem_succ_iff.mp (show a ∈ SetTheory.succ n from before) with rfl | h
    · exact .inr (subset_refl _)
    · exact .inr ((IsOrdinal.nat hn).toIsTransitive.transitive _ h)

/-- Transport a relation that each carrier embedding preserves in
both directions from one common time to a later one. -/
private theorem CarrierRun.compare_at {X maps m n a b f g p q : V} {R : V → V → Prop}
    (defined : ℒₛₑₜ-relation[V] R) (left : CarrierRun X maps m a f) (right : CarrierRun X maps n b g)
    (preserves : ∀ t ∈ (ω : V), ∀ x ∈ X, ∀ y ∈ X,
      R x y ↔ R (value (znth maps t) x) (value (znth maps t) y))
    (hp : p ∈ (ω : V)) (hq : q ∈ (ω : V)) (startLeft : m ⊆ p) (startRight : n ⊆ p) (le : p ⊆ q) :
    R (znth f p) (znth g p) ↔ R (znth f q) (znth g q) := by
  let P (t : V) := p ⊆ t → (R (znth f p) (znth g p) ↔ R (znth f t) (znth g t))
  have all : ∀ t ∈ (ω : V), P t := by
    have defP : ℒₛₑₜ-predicate[V] P := by
      letI := defined
      unfold P
      definability
    apply naturalNumber_induction P defP
    · intro h
      have eq : p = (0 : V) := subset_antisymm h (by simp [zero_def])
      change R (znth f p) (znth g p) ↔ R (znth f 0) (znth g 0)
      rw [eq]
    · intro k hk prior sub
      change R (znth f p) (znth g p) ↔ R (znth f (SetTheory.succ k)) (znth g (SetTheory.succ k))
      rcases natural_below_successor hp hk sub with equal | earlier
      · rw [equal]
      · rw [left.after k hk (subset_trans startLeft earlier), right.after k hk (subset_trans startRight earlier)]
        exact (prior earlier).trans (preserves k hk _ (left.value_mem hk) _ (right.value_mem hk))
  exact all q hq le

@[expose] noncomputable def CarrierPairs (X : V) : V := (ω : V) ×ˢ X

theorem time_in_pairs {X p : V} (hp : p ∈ CarrierPairs X) : kpair.π₁ p ∈ (ω : V) := by
  obtain ⟨a, ha, b, _, rfl⟩ := mem_prod_iff.mp hp
  rwa [kpair.π₁_kpair]

theorem value_in_pairs {X p : V} (hp : p ∈ CarrierPairs X) : kpair.π₂ p ∈ X := by
  obtain ⟨a, _, b, hb, rfl⟩ := mem_prod_iff.mp hp
  rwa [kpair.π₂_kpair]

/-- Compare the two representatives at a common later stage. For
equality this is the direct-limit equivalence; for membership it is
the direct-limit relation. -/
@[expose] def CarrierCompare (R : V → V → Prop) (X maps p q : V) : Prop :=
  ∃ t ∈ (ω : V), kpair.π₁ p ⊆ t ∧ kpair.π₁ q ⊆ t ∧
    ∃ f g, CarrierRun X maps (kpair.π₁ p) (kpair.π₂ p) f ∧
      CarrierRun X maps (kpair.π₁ q) (kpair.π₂ q) g ∧ R (znth f t) (znth g t)

def carrierCompareDef (relation : SetTheorySemisentence 2) : SetTheorySemisentence 4 :=
  “C maps p q. ∃ N, !isω N ∧ ∃ t ∈ N, ∃ n m a b f g x y,
    !kpair.π₁.dfn n p ∧ !kpair.π₁.dfn m q ∧ !kpair.π₂.dfn a p ∧ !kpair.π₂.dfn b q ∧
    !isSubsetOf n t ∧ !isSubsetOf m t ∧ !carrierRunDef C maps n a f ∧ !carrierRunDef C maps m b g ∧
    !znth.dfn x f t ∧ !znth.dfn y g t ∧ !relation x y”

theorem carrierCompare_defines {R : V → V → Prop} {relation : SetTheorySemisentence 2}
    (defined : ℒₛₑₜ-relation[V] R via relation) :
    ℒₛₑₜ-relation₄[V] (CarrierCompare R) via carrierCompareDef relation :=
  .mk fun v => by simp [carrierCompareDef, CarrierCompare, ω.defined.iff, kpair.π₁.defined.iff,
    kpair.π₂.defined.iff, isSubsetOf, subset_def, carrierRun_defines.iff, znth.defined.iff, defined.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem carrierCompare_definable_with_maps (X : V) (R : V → V → Prop)
    (defined : ℒₛₑₜ-relation[V] R) : ℒₛₑₜ-relation₃[V] (CarrierCompare R X) := by
  letI := carrierRun_definable_with_maps X
  letI := defined
  unfold CarrierCompare
  definability

theorem carrierCompare_definable (X maps : V) (R : V → V → Prop)
    (defined : ℒₛₑₜ-relation[V] R) : ℒₛₑₜ-relation[V] (CarrierCompare R X maps) := by
  letI := carrierCompare_definable_with_maps X R defined
  exact DefinableRel₃.comp (P := CarrierCompare R X) (DefinableFunction.const maps)
    (DefinableFunction.projection 0) (DefinableFunction.projection 1)

theorem carrierCompare_iff_at {X maps p q f g n : V} {R : V → V → Prop}
    (defined : ℒₛₑₜ-relation[V] R)
    (preserves : ∀ t ∈ (ω : V), ∀ x ∈ X, ∀ y ∈ X,
      R x y ↔ R (value (znth maps t) x) (value (znth maps t) y))
    (left : CarrierRun X maps (kpair.π₁ p) (kpair.π₂ p) f)
    (right : CarrierRun X maps (kpair.π₁ q) (kpair.π₂ q) g)
    (hn : n ∈ (ω : V)) (beforeP : kpair.π₁ p ⊆ n) (beforeQ : kpair.π₁ q ⊆ n) :
    CarrierCompare R X maps p q ↔ R (znth f n) (znth g n) := by
  constructor
  · rintro ⟨j, hj, hp, hq, f', g', left', right', h⟩
    have ls : f' = f := left'.unique left
    have rs : g' = g := right'.unique right
    rw [ls, rs] at h
    obtain ⟨t, ht, jt, nt⟩ := common_time hj hn
    exact (left.compare_at defined right preserves hn ht beforeP beforeQ nt).mpr
      ((left.compare_at defined right preserves hj ht hp hq jt).mp h)
  · exact fun h => ⟨n, hn, beforeP, beforeQ, f, g, left, right, h⟩

/-- Set-sequences of carrier embeddings need only supply function
graphs and preservation of equality and membership. -/
structure CarrierSystem (X maps : V) : Prop where
  function : ∀ n ∈ (ω : V), znth maps n ∈ X ^ X
  compares : ∀ n ∈ (ω : V), ∀ x ∈ X, ∀ y ∈ X,
    (x = y ↔ value (znth maps n) x = value (znth maps n) y) ∧
      (x ∈ y ↔ value (znth maps n) x ∈ value (znth maps n) y)

theorem carrierSystem_definable (X : V) : ℒₛₑₜ-predicate[V] (CarrierSystem X) := by
  let checks (maps : V) :=
    (∀ n ∈ (ω : V), znth maps n ∈ X ^ X) ∧
      ∀ n ∈ (ω : V), ∀ x ∈ X, ∀ y ∈ X,
        (x = y ↔ value (znth maps n) x = value (znth maps n) y) ∧
          (x ∈ y ↔ value (znth maps n) x ∈ value (znth maps n) y)
  have defined : ℒₛₑₜ-predicate[V] checks := by unfold checks; definability
  exact defined.of_iff fun _ => ⟨fun h => ⟨h.function, h.compares⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

theorem CarrierSystem.run {X maps p : V} (system : CarrierSystem X maps) (hp : p ∈ CarrierPairs X) :
    ∃ f, CarrierRun X maps (kpair.π₁ p) (kpair.π₂ p) f :=
  carrierRun_exists (value_in_pairs hp) system.function

theorem CarrierSystem.agrees_refl {X maps p : V} (system : CarrierSystem X maps)
    (hp : p ∈ CarrierPairs X) : CarrierCompare Eq X maps p p := by
  obtain ⟨f, run⟩ := system.run hp
  exact ⟨_, time_in_pairs hp, subset_refl _, subset_refl _, f, f, run, run, rfl⟩

theorem agrees_symm {X maps p q : V} (agrees : CarrierCompare Eq X maps p q) :
    CarrierCompare Eq X maps q p := by
  obtain ⟨t, ht, hp, hq, f, g, left, right, eq⟩ := agrees
  exact ⟨t, ht, hq, hp, g, f, right, left, eq.symm⟩

theorem CarrierSystem.agrees_trans {X maps p q r : V} (system : CarrierSystem X maps)
    (first : CarrierCompare Eq X maps p q) (second : CarrierCompare Eq X maps q r) :
    CarrierCompare Eq X maps p r := by
  obtain ⟨i, hi, pi, qi, f, g, left, middle, firstEq⟩ := first
  obtain ⟨j, hj, qj, rj, g', h, middle', right, secondEq⟩ := second
  have same : g' = g := middle'.unique middle
  rw [same] at secondEq
  obtain ⟨t, ht, it, jt⟩ := common_time hi hj
  have preserve (n : V) (hn : n ∈ (ω : V)) (a : V) (ha : a ∈ X) (b : V) (hb : b ∈ X) :=
    (system.compares n hn a ha b hb).1
  have eq₁ := (left.compare_at (R := Eq) (by definability) middle preserve hi ht pi qi it).mp firstEq
  have eq₂ := (middle.compare_at (R := Eq) (by definability) right preserve hj ht qj rj jt).mp secondEq
  exact ⟨t, ht, subset_trans pi it, subset_trans rj jt, f, h, left, right, eq₁.trans eq₂⟩

theorem CarrierSystem.compare_congr_left {X maps p p' q : V} (system : CarrierSystem X maps)
    {R : V → V → Prop} (defined : ℒₛₑₜ-relation[V] R)
    (preserves : ∀ t ∈ (ω : V), ∀ x ∈ X, ∀ y ∈ X,
      R x y ↔ R (value (znth maps t) x) (value (znth maps t) y))
    (hp : p ∈ CarrierPairs X) (hp' : p' ∈ CarrierPairs X) (hq : q ∈ CarrierPairs X)
    (equivalent : CarrierCompare Eq X maps p p') :
    CarrierCompare R X maps p q ↔ CarrierCompare R X maps p' q := by
  obtain ⟨f, left⟩ := system.run hp
  obtain ⟨f', left'⟩ := system.run hp'
  obtain ⟨g, right⟩ := system.run hq
  obtain ⟨n, hn, pn, p'n⟩ := common_time (time_in_pairs hp) (time_in_pairs hp')
  obtain ⟨t, ht, nt, qt⟩ := common_time hn (time_in_pairs hq)
  have pt := subset_trans pn nt
  have p't := subset_trans p'n nt
  have equal := (carrierCompare_iff_at (R := Eq) (by definability) (fun k hk x hx y hy =>
    (system.compares k hk x hx y hy).1) left left' ht pt p't).mp equivalent
  have before := carrierCompare_iff_at defined preserves left right ht pt qt
  have after := carrierCompare_iff_at defined preserves left' right ht p't qt
  rw [equal] at before
  exact before.trans after.symm

/-- Advancing a representative by its given map leaves its class
unchanged. This compares the system to its first tail. -/
theorem CarrierSystem.agrees_with_advance {X maps n x : V} (system : CarrierSystem X maps)
    (hn : n ∈ (ω : V)) (hx : x ∈ X) :
    CarrierCompare Eq X maps (⟨n, x⟩ₖ : V)
      (⟨SetTheory.succ n, value (znth maps n) x⟩ₖ : V) := by
  let p : V := ⟨n, x⟩ₖ
  let b := value (znth maps n) x
  let q : V := ⟨SetTheory.succ n, b⟩ₖ
  have hp : p ∈ CarrierPairs X := mem_prod_iff.mpr ⟨n, hn, x, hx, rfl⟩
  have bIn : b ∈ X := by
    obtain ⟨y, hy, entry⟩ := exists_of_mem_function (system.function n hn) x hx
    letI := IsFunction.of_mem (system.function n hn)
    have h : b = y := value_of_entry entry
    exact h.symm ▸ hy
  have hq : q ∈ CarrierPairs X := mem_prod_iff.mpr ⟨_, ω_succ_closed hn, b, bIn, rfl⟩
  obtain ⟨f, left⟩ := system.run hp
  obtain ⟨g, right⟩ := system.run hq
  have atN : znth f n = x := by
    simpa only [p, kpair.π₁_kpair, kpair.π₂_kpair] using left.at_start (time_in_pairs hp)
  have move : znth f (SetTheory.succ n) = b := by
    have sub : kpair.π₁ p ⊆ n := by simp [p]
    rw [left.after n hn sub, atN]
  have same : znth g (SetTheory.succ n) = b := by
    simpa only [q, kpair.π₁_kpair, kpair.π₂_kpair] using right.at_start (time_in_pairs hq)
  have pt : kpair.π₁ p ⊆ SetTheory.succ n := by
    simp only [p, kpair.π₁_kpair]
    exact fun a ha => mem_succ_iff.mpr (.inr ha)
  have qt : kpair.π₁ q ⊆ SetTheory.succ n := by simp [q]
  exact ⟨_, ω_succ_closed hn, pt, qt, f, g, left, right, move.trans same.symm⟩

private def MinimalTime (X maps p : V) : Prop :=
  ¬ ∃ q ∈ CarrierPairs X, kpair.π₁ q ∈ kpair.π₁ p ∧ CarrierCompare Eq X maps p q

/-- The quotient needs no sets of equivalence classes. An injective
carrier system has one representative at the least time of a class. -/
noncomputable def carrierLimitNodes (X maps : V) : V :=
  sep (CarrierPairs X) (MinimalTime X maps) (by
    letI := carrierCompare_definable X maps Eq (by definability)
    unfold MinimalTime CarrierPairs
    definability)

theorem mem_carrierLimitNodes {X maps p : V} : p ∈ carrierLimitNodes X maps ↔ p ∈ CarrierPairs X ∧
    ¬ ∃ q ∈ CarrierPairs X, kpair.π₁ q ∈ kpair.π₁ p ∧ CarrierCompare Eq X maps p q := mem_sep_iff

theorem carrierLimitNodes_subset (X maps : V) : carrierLimitNodes X maps ⊆ CarrierPairs X :=
  fun _ h => (mem_carrierLimitNodes.mp h).1

theorem CarrierSystem.representative {X maps p : V} (system : CarrierSystem X maps)
    (hp : p ∈ CarrierPairs X) :
    ∃ q ∈ carrierLimitNodes X maps, CarrierCompare Eq X maps p q := by
  let occurs (t : V) := ∃ q ∈ CarrierPairs X, kpair.π₁ q = t ∧ CarrierCompare Eq X maps p q
  have defined : ℒₛₑₜ-predicate[V] occurs := by
    letI := carrierCompare_definable X maps Eq (by definability)
    unfold occurs CarrierPairs
    definability
  let start := (IsOrdinal.nat (time_in_pairs hp)).toOrdinal
  obtain ⟨time, available, least⟩ :=
    exists_minimal occurs defined ⟨start, p, hp, rfl, system.agrees_refl hp⟩
  obtain ⟨q, hq, atTime, agrees⟩ := available
  refine ⟨q, mem_carrierLimitNodes.mpr ⟨hq, ?_⟩, agrees⟩
  rintro ⟨r, hr, earlier, agrees'⟩
  let candidate := (IsOrdinal.nat (time_in_pairs hr)).toOrdinal
  have appeared : occurs candidate := ⟨r, hr, rfl, system.agrees_trans agrees agrees'⟩
  have before : candidate < time := Eq.mp (congrArg (fun t : V => kpair.π₁ r ∈ t) atTime) earlier
  exact not_lt_of_ge (least candidate appeared) before

theorem CarrierSystem.same_representative {X maps p q : V} (system : CarrierSystem X maps)
    (hp : p ∈ carrierLimitNodes X maps) (hq : q ∈ carrierLimitNodes X maps)
    (agrees : CarrierCompare Eq X maps p q) : p = q := by
  obtain ⟨pIn, pMin⟩ := mem_carrierLimitNodes.mp hp
  obtain ⟨qIn, qMin⟩ := mem_carrierLimitNodes.mp hq
  let α := (IsOrdinal.nat (time_in_pairs pIn)).toOrdinal
  let β := (IsOrdinal.nat (time_in_pairs qIn)).toOrdinal
  rcases lt_trichotomy α β with early | equal | late
  · exact (qMin ⟨p, pIn, early, agrees_symm agrees⟩).elim
  · have time : kpair.π₁ p = kpair.π₁ q := congrArg Ordinal.val equal
    obtain ⟨f, left⟩ := system.run pIn
    obtain ⟨g, right⟩ := system.run qIn
    have qSide : kpair.π₁ q ⊆ kpair.π₁ p := by
      rw [← time]
    have compared := (carrierCompare_iff_at (R := Eq) (by definability) (fun n hn x hx y hy =>
      (system.compares n hn x hx y hy).1) left right (time_in_pairs pIn) (subset_refl _) qSide).mp agrees
    have leftAt := left.at_start (time_in_pairs pIn)
    have rightAt := right.at_start (time_in_pairs qIn)
    have value : kpair.π₂ p = kpair.π₂ q :=
      leftAt.symm.trans (compared.trans ((congrArg (znth g) time).trans rightAt))
    obtain ⟨a, _, b, _, rfl⟩ := mem_prod_iff.mp pIn
    obtain ⟨c, _, d, _, rfl⟩ := mem_prod_iff.mp qIn
    simp only [kpair.π₁_kpair] at time
    simp only [kpair.π₂_kpair] at value
    rw [time, value]
  · exact (pMin ⟨q, qIn, late, agrees⟩).elim

local notation "E" => (fun (a b : V) => a ∈ b)

theorem carrierLimit_extensional {X maps : V} (system : CarrierSystem X maps) (transitive : IsTransitive X) :
    Collapse.InternallyExtensional (carrierLimitNodes X maps) (CarrierCompare E X maps) := by
  intro p hp q hq same
  have pIn := (mem_carrierLimitNodes.mp hp).1
  have qIn := (mem_carrierLimitNodes.mp hq).1
  obtain ⟨f, left⟩ := system.run pIn
  obtain ⟨g, right⟩ := system.run qIn
  obtain ⟨t, ht, pt, qt⟩ := common_time (time_in_pairs pIn) (time_in_pairs qIn)
  have compareMem (n : V) (hn : n ∈ (ω : V)) (a : V) (ha : a ∈ X) (b : V) (hb : b ∈ X) :=
    (system.compares n hn a ha b hb).2
  have inX (z : V) (hz : z ∈ X) : z ∈ znth f t ↔ z ∈ znth g t := by
    let w : V := ⟨t, z⟩ₖ
    have wIn : w ∈ CarrierPairs X := mem_prod_iff.mpr ⟨t, ht, z, hz, rfl⟩
    obtain ⟨r, hr, equiv⟩ := system.representative wIn
    obtain ⟨fw, runW⟩ := system.run wIn
    have wi : kpair.π₁ w = t := kpair.π₁_kpair t z
    have wBound : kpair.π₁ w ⊆ t := wi.symm ▸ subset_refl t
    have zAt : znth fw t = z := by
      simpa only [w, kpair.π₁_kpair, kpair.π₂_kpair] using runW.at_start (time_in_pairs wIn)
    have rIn := (mem_carrierLimitNodes.mp hr).1
    have first := (carrierCompare_iff_at (R := E) (by definability) compareMem runW left ht wBound pt)
    have second := (carrierCompare_iff_at (R := E) (by definability) compareMem runW right ht wBound qt)
    rw [zAt] at first second
    exact first.symm.trans ((system.compare_congr_left (R := E) (by definability) compareMem wIn rIn pIn equiv).trans
      ((same r hr).trans ((system.compare_congr_left (R := E) (by definability) compareMem wIn rIn qIn equiv).symm.trans second)))
  have equal : znth f t = znth g t := by
    apply mem_ext_iff.mpr
    intro z
    exact ⟨fun h => (inX z (transitive.transitive _ (left.value_mem ht) z h)).mp h,
      fun h => (inX z (transitive.transitive _ (right.value_mem ht) z h)).mpr h⟩
  exact system.same_representative hp hq ⟨t, ht, pt, qt, f, g, left, right, equal⟩

end OpenTuring.Theory.I0.Iteration
