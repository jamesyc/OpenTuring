module
public import OpenTuring.SetTheory.Classes.FoundationElementarity
public import OpenTuring.SetTheory.Choice.FromChoice

@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

set_option maxHeartbeats 1200000

namespace OpenTuring.SetTheory.Classes.InternalGame

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Choice OpenTuring.SetTheory.Classes

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun x y : V => x ∈ y)

/-- How to read a partial correspondence from a position in the game. -/
structure PositionReading (V : Type) [SetStructure V] where
  read : V → V → V → Prop
  definable : ℒₛₑₜ-relation₃[V] read
  mono : ∀ {p q x y}, p ⊆ q → read p x y → read q x y

variable (G : PositionReading V)

def AtomicPosition (d p : V) : Prop :=
  ∀ a ∈ d, ∀ b ∈ d, ∀ c ∈ d, ∀ e ∈ d,
    G.read p a b → G.read p c e → (a ∈ c ↔ b ∈ e)

def Answers (d next p : V) : Prop :=
  ∀ x ∈ d, ∃ q ∈ next, p ⊆ q ∧
    (∃ y ∈ d, G.read q y x) ∧ (∃ y ∈ d, G.read q x y)

def PrecedingLayer (d seeds next prior : V) : Prop :=
  seeds ⊆ prior ∧ ∀ p ∈ prior, Answers G d next p

theorem precedingLayer_definable (d seeds : V) :
    ℒₛₑₜ-relation (PrecedingLayer G d seeds) := by
  have reads := G.definable
  unfold PrecedingLayer Answers
  definability

structure GameLayers (d seeds : V) where
  sequence : V
  valid : Seq sequence
  length : lh sequence = (ω : V)
  atom : ∀ p ∈ znth sequence 0, AtomicPosition G d p
  plays : ∀ n ∈ (ω : V), PrecedingLayer G d seeds (znth sequence n) (znth sequence (succ n))

/-- Pointed DC internalizes the predecessor iteration. The resulting game
layers exist along the full natural-number object of the model. -/
theorem gameLayers_exists (dc : PointedDC V) {d seeds K : V}
    (atom : ∃ s ∈ K, ∀ p ∈ s, AtomicPosition G d p)
    (predecessorSpec : ∀ x ∈ K, ∃ y ∈ K, PrecedingLayer G d seeds x y) :
    Nonempty (GameLayers G d seeds) := by
  obtain ⟨base, inK, first⟩ := atom
  let step (x y : V) := PrecedingLayer G d seeds x y
  have defined := precedingLayer_definable G d seeds
  obtain ⟨r, spec⟩ := separation_exists (K ×ˢ K)
    (fun z => ∃ x y, z = (⟨x,y⟩ₖ : V) ∧ step x y) (by definability)
  have edge (x y : V) : ⟨x,y⟩ₖ ∈ r ↔ x ∈ K ∧ y ∈ K ∧ step x y := by
    rw [spec]
    simp only [kpair_mem_iff, kpair_iff]
    constructor
    · rintro ⟨⟨xt,yt⟩,u,v,⟨rfl,rfl⟩,play⟩
      exact ⟨xt,yt,play⟩
    · rintro ⟨xt,yt,play⟩
      exact ⟨⟨xt,yt⟩,x,y,⟨rfl,rfl⟩,play⟩
  obtain ⟨c, fn, start, chain⟩ := dc r K base (fun p hp => ((spec p).mp hp).1) inK (by
    intro x hx
    obtain ⟨y, hy, includes, plays⟩ := predecessorSpec x hx
    exact ⟨y, hy, (edge x y).mpr ⟨hx, hy, includes, plays⟩⟩)
  have length := domain_eq_of_mem_function fn
  let seq : Seq c := ⟨IsFunction.of_mem fn, ω, length, IsOrdinal.ω⟩
  have size := seq.lh_eq_of length
  have baseRead := seq.znth_eq_of_mem start
  refine ⟨⟨c, seq, size, ?_, ?_⟩⟩
  · rw [baseRead]
    exact first
  · intro n hn
    have old := seq.znth (size.symm ▸ hn)
    have next := seq.znth (size.symm ▸ ω_succ_closed hn)
    exact ((edge _ _).mp (chain n hn _ _ old next)).2.2

variable {G}

theorem GameLayers.atomic_at {d seeds : V} (layers : GameLayers G d seeds)
    (point : ∃ x, x ∈ d) :
    ∀ n ∈ (ω : V), ∀ p ∈ znth layers.sequence n, AtomicPosition G d p := by
  apply naturalNumber_induction
  · have reads := G.definable
    unfold AtomicPosition
    definability
  · exact layers.atom
  · intro n hn ih p hp a ad b bd c cd e ed ab ce
    obtain ⟨x, xd⟩ := point
    obtain ⟨q, hq, sub, _, _⟩ := (layers.plays n hn).2 p hp x xd
    exact ih q hq a ad b bd c cd e ed (G.mono sub ab) (G.mono sub ce)

def ReadsPosition (G : PositionReading V) (p args images : V) : Prop :=
  ∀ i ∈ lh args, G.read p (znth args i) (znth images i)

private theorem ReadsPosition.extend {p q a b : V} (reads : ReadsPosition G p a b)
    (sub : p ⊆ q) : ReadsPosition G q a b := by
  intro i hi
  exact G.mono sub (reads i hi)

private theorem ReadsPosition.append {d p a b x y n : V} (reads : ReadsPosition G p a b)
    (as : Tuple d a n) (bs : Tuple d b n) (entry : G.read p x y) :
    ReadsPosition G p (a ⁀' x) (b ⁀' y) := by
  intro i inside
  rw [as.1.lh_seqCons] at inside
  rcases mem_succ_iff.mp inside with same | old
  · subst i
    have right : lh a = lh b := as.2.1.trans bs.2.1.symm
    rw [(as.1.seqCons x).znth_eq_of_mem (Seq.mem_seqCons a x), right,
      (bs.1.seqCons y).znth_eq_of_mem (Seq.mem_seqCons b y)]
    exact entry
  · have older : i ∈ lh b := as.2.1.trans bs.2.1.symm ▸ old
    rw [(as.1.seqCons x).znth_eq_of_mem ((Seq.mem_seqCons_iff_of_lt old).mpr (as.1.znth old)),
      (bs.1.seqCons y).znth_eq_of_mem ((Seq.mem_seqCons_iff_of_lt older).mpr (bs.1.znth older))]
    exact reads i old

private theorem tuple_entry {d a n i : V} (t : Tuple d a n) (inside : i ∈ n) :
    znth a i ∈ d :=
  t.2.2 _ (mem_range_iff.mpr ⟨i, t.1.znth (t.2.1.symm ▸ inside)⟩)

theorem equality_agrees {d next p : V} (trans : IsTransitive d)
    (atomicLayer : ∀ q ∈ next, AtomicPosition G d q) (answers : Answers G d next p)
    {a b c e : V} (ad : a ∈ d) (bd : b ∈ d) (cd : c ∈ d) (ed : e ∈ d)
    (ab : G.read p a b) (ce : G.read p c e) : a = c ↔ b = e := by
  constructor
  · rintro rfl
    apply mem_ext_iff.mpr
    intro z
    by_cases zd : z ∈ d
    · obtain ⟨q, qNext, sub, ⟨u, ud, incoming⟩, _⟩ := answers z zd
      have zb := atomicLayer q qNext u ud z zd a ad b bd incoming (G.mono sub ab)
      have ze := atomicLayer q qNext u ud z zd a ad e ed incoming (G.mono sub ce)
      exact zb.symm.trans ze
    · exact iff_of_false (fun hz => zd (trans.transitive b bd z hz))
        (fun hz => zd (trans.transitive e ed z hz))
  · rintro rfl
    apply mem_ext_iff.mpr
    intro z
    by_cases zd : z ∈ d
    · obtain ⟨q, qNext, sub, _, ⟨u, ud, outgoing⟩⟩ := answers z zd
      have za := atomicLayer q qNext z zd u ud a ad b bd outgoing (G.mono sub ab)
      have zc := atomicLayer q qNext z zd u ud c cd b bd outgoing (G.mono sub ce)
      exact za.trans zc.symm
    · exact iff_of_false (fun hz => zd (trans.transitive a ad z hz))
        (fun hz => zd (trans.transitive c cd z hz))

private theorem satisfies_boundedEx {d word i args : V} (well : IsFormulaWord word)
    (inside : i ∈ lh word) (params : Tuple d args (nodeArity word i))
    (tag : nodeKind word i = 5) :
    Satisfies d word i args ↔
      ∃ x ∈ d, x ∈ znth args (secondOperand word i) ∧
        Satisfies d word (firstOperand word i) (args ⁀' x) := by
  obtain ⟨table, meaning⟩ := evaluation_exists d well
  rw [Satisfies.iff_mem well meaning, meaning.on_tuple well inside params,
    NodeSatisfies.boundedExistential tag]
  simp only [Satisfies.iff_mem well meaning]

/-- Predecessor layers preserve internally coded formulas up to their
internal depth bound. The induction ranges over the model's own omega. -/
theorem GameLayers.preserves {d seeds : V} (layers : GameLayers G d seeds)
    (trans : IsTransitive d) (point : ∃ x, x ∈ d)
    {word : V} (well : IsFormulaWord word) :
    ∀ n ∈ (ω : V), ∀ i ∈ n, i ∈ lh word → ∀ p ∈ znth layers.sequence n,
      ∀ a b, Tuple d a (nodeArity word i) → Tuple d b (nodeArity word i) →
        ReadsPosition G p a b → (Satisfies d word i a ↔ Satisfies d word i b) := by
  let : ℒₛₑₜ-function₂[V] (nodeArity : V → V → V) := nodeArity_defined
  let tuples := (tuple_defines (V := V)).to_definable
  let satisfies := (satisfies_defines (V := V)).to_definable
  apply naturalNumber_induction
  · have reading := G.definable
    unfold ReadsPosition
    definability
  · intro i hi
    exact (not_mem_empty (zero_def (V := V) ▸ hi)).elim
  · intro n hn ih i inSucc inWord p hp a b as bs reads
    have answers := (layers.plays n hn).2 p hp
    have oldAtom := layers.atomic_at point n hn
    have atom := layers.atomic_at point (succ n) (ω_succ_closed hn) p hp
    have older (j : V) (hj : j ∈ i) : j ∈ n ∧ j ∈ lh word := by
      have inN : j ∈ n := (mem_succ_iff.mp inSucc).elim (fun eq => eq ▸ hj)
        (fun earlier => (IsOrdinal.nat hn).toIsTransitive.transitive i earlier j hj)
      exact ⟨inN, (IsOrdinal.nat well.2.1).toIsTransitive.transitive i inWord j hj⟩
    have sub (j q : V) (hj : j ∈ i) (hq : q ∈ znth layers.sequence n)
        (u v : V) (us : Tuple d u (nodeArity word j))
        (vs : Tuple d v (nodeArity word j)) (rs : ReadsPosition G q u v) :=
      ih j (older j hj).1 (older j hj).2 q hq u v us vs rs
    have receive (j : V) (hj : j ∈ i) (arity : nodeArity word j = succ (nodeArity word i))
        {x y q : V} (hq : q ∈ znth layers.sequence n) (pq : p ⊆ q)
        (xd : x ∈ d) (yd : y ∈ d) (xy : G.read q x y) :
        Satisfies d word j (a ⁀' x) ↔ Satisfies d word j (b ⁀' y) := by
      apply sub j q hj hq
      · exact arity.symm ▸ as.append xd
      · exact arity.symm ▸ bs.append yd
      · exact (reads.extend pq).append as bs xy
    obtain ⟨_, alternatives⟩ := well.2.2 i inWord
    rcases alternatives with ⟨tag, left, right⟩ | ⟨tag, left, right⟩ | tag |
      ⟨tag, left, right, leftArity, rightArity⟩ | ⟨tag, child, arity⟩ |
      ⟨tag, child, bound, arity⟩
    · rw [Satisfies.leaf well inWord as (fun _ => NodeSatisfies.atomic_mem tag),
        Satisfies.leaf well inWord bs (fun _ => NodeSatisfies.atomic_mem tag)]
      exact atom _ (tuple_entry as left) _ (tuple_entry bs left)
        _ (tuple_entry as right) _ (tuple_entry bs right)
        (reads _ (as.2.1.symm ▸ left)) (reads _ (as.2.1.symm ▸ right))
    · rw [Satisfies.leaf well inWord as (fun _ => NodeSatisfies.atomic_eq tag),
        Satisfies.leaf well inWord bs (fun _ => NodeSatisfies.atomic_eq tag)]
      exact equality_agrees trans oldAtom answers
        (tuple_entry as left) (tuple_entry bs left) (tuple_entry as right) (tuple_entry bs right)
        (reads _ (as.2.1.symm ▸ left)) (reads _ (as.2.1.symm ▸ right))
    · rw [Satisfies.leaf well inWord as (fun _ => NodeSatisfies.falsity tag),
        Satisfies.leaf well inWord bs (fun _ => NodeSatisfies.falsity tag)]
    · rw [Satisfies.implication well inWord as tag, Satisfies.implication well inWord bs tag]
      obtain ⟨x, xd⟩ := point
      obtain ⟨q, hq, pq, _, _⟩ := answers x xd
      exact imp_congr
        (sub _ q left hq a b (leftArity.symm ▸ as) (leftArity.symm ▸ bs) (reads.extend pq))
        (sub _ q right hq a b (rightArity.symm ▸ as) (rightArity.symm ▸ bs) (reads.extend pq))
    · rw [Satisfies.existential well inWord as tag, Satisfies.existential well inWord bs tag]
      constructor
      · rintro ⟨x, xd, hs⟩
        obtain ⟨q, hq, pq, _, ⟨y, yd, xy⟩⟩ := answers x xd
        exact ⟨y, yd, (receive _ child arity hq pq xd yd xy).mp hs⟩
      · rintro ⟨y, yd, hs⟩
        obtain ⟨q, hq, pq, ⟨x, xd, xy⟩, _⟩ := answers y yd
        exact ⟨x, xd, (receive _ child arity hq pq xd yd xy).mpr hs⟩
    · rw [satisfies_boundedEx well inWord as tag, satisfies_boundedEx well inWord bs tag]
      constructor
      · rintro ⟨x, xd, bounded, hs⟩
        obtain ⟨q, hq, pq, _, ⟨y, yd, xy⟩⟩ := answers x xd
        have compare := oldAtom q hq x xd y yd _ (tuple_entry as bound) _ (tuple_entry bs bound)
          xy (G.mono pq (reads _ (as.2.1.symm ▸ bound)))
        exact ⟨y, yd, compare.mp bounded, (receive _ child arity hq pq xd yd xy).mp hs⟩
      · rintro ⟨y, yd, bounded, hs⟩
        obtain ⟨q, hq, pq, ⟨x, xd, xy⟩, _⟩ := answers y yd
        have compare := oldAtom q hq x xd y yd _ (tuple_entry as bound) _ (tuple_entry bs bound)
          xy (G.mono pq (reads _ (as.2.1.symm ▸ bound)))
        exact ⟨x, xd, compare.mpr bounded, (receive _ child arity hq pq xd yd xy).mpr hs⟩

/-- The directed clause combines the at most two tokens needed for a
binary formula. Both the formula word and the predecessor run can be
nonstandard. -/
theorem GameLayers.preserves_binary_of_tokens {d seeds g : V} (layers : GameLayers G d seeds)
    (trans : IsTransitive d) (point : ∃ x, x ∈ d) {Token : Type*} (fallback : Token)
    (entry : Token → V → V → Prop)
    (read : ∀ x y, ⟨x,y⟩ₖ ∈ g → ∃ t, entry t x y)
    (cover : ∀ a b, ∃ p ∈ seeds,
      (∀ x y, entry a x y → G.read p x y) ∧ (∀ x y, entry b x y → G.read p x y))
    {word i a b : V} (well : IsFormulaWord word) (inWord : i ∈ lh word)
    (arity : nodeArity word i ⊆ (2 : V))
    (as : Tuple d a (nodeArity word i)) (bs : Tuple d b (nodeArity word i))
    (reads : ReadsTuple g a b) : Satisfies d word i a ↔ Satisfies d word i b := by
  have pick (index : V) : ∃ t, index ∈ lh a → entry t (znth a index) (znth b index) := by
    by_cases inside : index ∈ lh a
    · obtain ⟨t,ht⟩ := read _ _ (reads.each index inside)
      exact ⟨t,fun _ => ht⟩
    · exact ⟨fallback,fun h => (inside h).elim⟩
  obtain ⟨first,firstData⟩ := pick 0
  obtain ⟨second,secondData⟩ := pick 1
  obtain ⟨position, positionJ, firstIn, secondIn⟩ := cover first second
  have fit : ReadsPosition G position a b := by
    intro index inside
    have little := arity index (as.2.1 ▸ inside)
    obtain ⟨slot, rfl⟩ := mem_ofNat_iff.mp little
    have slots : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
    rcases slots slot with rfl | rfl
    · exact firstIn _ _ (firstData inside)
    · exact secondIn _ _ (secondData inside)
  have iNat := (show IsTransitive (ω : V) from inferInstance).transitive _ well.2.1 _ inWord
  exact layers.preserves trans point well (succ i) (ω_succ_closed iNat)
    i (mem_succ_self _) inWord position ((layers.plays i iNat).1 _ positionJ) a b as bs fit

end OpenTuring.SetTheory.Classes.InternalGame
