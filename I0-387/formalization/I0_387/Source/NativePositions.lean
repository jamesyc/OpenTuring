module
public import I0_387.Source.NativeTokens
public import OpenTuring.SetTheory.Classes.FoundationElementarity
public import OpenTuring.SetTheory.Coding.FormulaWords

@[expose] public section

/-! Actual native tuples represent token positions. Extensions preserve
all old, possibly inert, members and add the new tuple's canonical edges. -/
namespace I0_387Native.NativePositions
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes
open OpenTuring.SetTheory.Coding.FormulaWords (Tuple)
open I0_387.Source
open NativeTokens
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun x y : V => x∈y)

def Pairs (s t x y : V) := ∃ i∈lh s, znth s i=x ∧ znth t i=y
def Represents (d p s t : V) := ∀ x∈d, ∀ y∈d, graph E d p x y ↔ Pairs s t x y
instance pairs_definable : ℒₛₑₜ-relation₄[V] Pairs := by unfold Pairs; definability
theorem represents_definable (d : V) : ℒₛₑₜ-relation₃[V] (Represents d) := by
  unfold Represents graph; definability

private theorem last (s a : V) (hs : Seq s) : znth (s ⁀' a) (lh s)=a :=
  (hs.seqCons a).znth_eq_of_mem (Seq.mem_seqCons s a)
private theorem before (s a : V) (hs : Seq s) {i : V} (hi : i∈lh s) : znth (s ⁀' a) i=znth s i :=
  (hs.seqCons a).znth_eq_of_mem ((Seq.mem_seqCons_iff_of_lt hi).mpr (hs.znth hi))

theorem pairs_append {s t : V} (ss : Seq s) (tt : Seq t) (length : lh t=lh s) (a b x y : V) :
    Pairs (s ⁀' a) (t ⁀' b) x y ↔ Pairs s t x y ∨ x=a ∧ y=b := by
  constructor
  · rintro ⟨i,hi,left,right⟩
    rw [ss.lh_seqCons] at hi
    rcases mem_succ_iff.mp hi with rfl|hi
    · rw [last s a ss] at left
      rw [←length,last t b tt] at right
      exact .inr ⟨left.symm,right.symm⟩
    · rw [before s a ss hi] at left
      rw [before t b tt (length.symm ▸ hi)] at right
      exact .inl ⟨i,hi,left,right⟩
  · rintro (⟨i,hi,left,right⟩|⟨rfl,rfl⟩)
    · exact ⟨i,ss.lh_seqCons a ▸ mem_succ_iff.mpr (.inr hi),
        (before s a ss hi).trans left,(before t b tt (length.symm ▸ hi)).trans right⟩
    · exact ⟨lh s,ss.lh_seqCons x ▸ mem_succ_self _,last s x ss,length ▸ last t y tt⟩

theorem empty_tuple (d : V) : Tuple d (0 : V) 0 := by simp [Tuple,zero_def]
theorem empty_reads (g : V) : ReadsTuple g (0 : V) 0 := by
  refine ⟨by simp [zero_def],rfl,?_⟩
  intro i hi; simpa [zero_def] using hi

noncomputable def listed {d : V} : List (Point d) → V
  | [] => 0
  | x::xs => listed xs ⁀' x.val

private theorem ReadsTuple.append {g s t x y : V} (reads : ReadsTuple g s t)
    (ss : Seq s) (entry : ⟨x,y⟩ₖ ∈ g) : ReadsTuple g (s ⁀' x) (t ⁀' y) := by
  refine ⟨reads.sequence.seqCons y, ?_, ?_⟩
  · rw [reads.sequence.lh_seqCons, ss.lh_seqCons, reads.length]
  · intro i inside
    rw [ss.lh_seqCons] at inside
    rcases mem_succ_iff.mp inside with rfl | earlier
    · rw [last s x ss, ← reads.length, last t y reads.sequence]
      exact entry
    · rw [before s x ss earlier, before t y reads.sequence (reads.length.symm ▸ earlier)]
      exact reads.each i earlier

private theorem listed_spec {d g : V} (f : Point d → Point d)
    (code : ∀ x y, ⟨x.val, y.val⟩ₖ ∈ g ↔ y=f x) (xs : List (Point d)) :
    ∃ n∈(ω : V), Tuple d (listed xs) n ∧ Tuple d (listed (xs.map f)) n ∧
      ReadsTuple g (listed xs) (listed (xs.map f)) ∧
      ∀ x y : Point d, Pairs (listed xs) (listed (xs.map f)) x.val y.val ↔ x∈xs ∧ y=f x := by
  induction xs with
  | nil =>
    refine ⟨0,zero_mem_ω,empty_tuple d,empty_tuple d,empty_reads g,?_⟩
    intro x y; simp [listed,Pairs,zero_def]
  | cons a xs ih =>
    obtain ⟨n,hn,left,right,reads,pairs⟩ := ih
    refine ⟨succ n,ω_succ_closed hn,left.append a.property,right.append (f a).property,
      ReadsTuple.append reads left.1 ((code a (f a)).mpr rfl),?_⟩
    intro x y
    change Pairs (listed xs ⁀' a.val) (listed (xs.map f) ⁀' (f a).val) x.val y.val ↔ _
    rw [pairs_append left.1 right.1 (right.2.1.trans left.2.1.symm),pairs]
    constructor
    · rintro (⟨mem,eq⟩|⟨eq,hit⟩)
      · exact ⟨List.mem_cons_of_mem a mem,eq⟩
      · have same : x=a := Subtype.ext eq
        exact ⟨List.mem_cons.mpr (.inl same),same.symm ▸ Subtype.ext hit⟩
    · rintro ⟨mem,eq⟩
      rcases List.mem_cons.mp mem with same|mem
      · subst x; exact .inr ⟨rfl,congrArg Subtype.val eq⟩
      · exact .inl ⟨mem,eq⟩

theorem hull_rep {d g : V} (trans : IsTransitive d) (f : Point d → Point d)
    (code : ∀ x y, ⟨x.val, y.val⟩ₖ ∈ g ↔ y=f x) {p : V} (hp : p∈hull d g) :
    ∃ n∈(ω : V), ∃ s t, Tuple d s n ∧ Tuple d t n ∧ ReadsTuple g s t ∧ Represents d p s t := by
  obtain ⟨a,b,desc⟩ := asPosition d g trans f code hp
  let xs := a.toList++b.toList
  obtain ⟨n,hn,left,right,reads,pairs⟩ := listed_spec f code xs
  refine ⟨n,hn,listed xs,listed (xs.map f),left,right,reads,?_⟩
  intro x hx y hy
  let X : Point d := ⟨x,hx⟩
  let Y : Point d := ⟨y,hy⟩
  have mem : X∈xs ↔ a=some X ∨ b=some X := by simp [xs]
  exact (source_graph_iff d trans p X Y).trans ((desc X Y).trans
    ((and_congr_left fun _ => mem.symm).trans (pairs X Y).symm))

noncomputable def edgeSet (d s t : V) : V :=
  repl (fun i => edge d (znth s i) (znth t i)) (by definability) (lh s)
theorem edgeSet_mem (d s t p : V) : p∈edgeSet d s t ↔ ∃ i∈lh s, p=edge d (znth s i) (znth t i) := repl_spec _
theorem edgeSet_bounded {d s t n : V} (left : Tuple d s n) (right : Tuple d t n) : edgeSet d s t⊆cap d := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := (edgeSet_mem d s t p).mp hp
  have ti : i∈lh t := right.2.1.symm ▸ (left.2.1 ▸ hi)
  exact edge_bounded d (left.2.2 _ (mem_range_iff.mpr ⟨i,left.1.znth hi⟩))
    (right.2.2 _ (mem_range_iff.mpr ⟨i,right.1.znth ti⟩))

theorem edgeSet_rep {d s t n : V} (trans : IsTransitive d) (left : Tuple d s n) (right : Tuple d t n) :
    Represents d (edgeSet d s t) s t := by
  intro x hx y hy
  let X : Point d := ⟨x,hx⟩
  let Y : Point d := ⟨y,hy⟩
  rw [source_graph_iff d trans _ X Y]
  constructor
  · rintro ⟨p,hp,token⟩
    obtain ⟨i,hi,rfl⟩ := (edgeSet_mem d s t p).mp hp
    have ti : i∈lh t := right.2.1.symm ▸ (left.2.1 ▸ hi)
    let A : Point d := ⟨znth s i,left.2.2 _ (mem_range_iff.mpr ⟨i,left.1.znth hi⟩)⟩
    let B : Point d := ⟨znth t i,right.2.2 _ (mem_range_iff.mpr ⟨i,right.1.znth ti⟩)⟩
    obtain ⟨same,hit⟩ := ((stage d trans).edge_token A B X Y).mp token
    exact ⟨i,hi,(congrArg Subtype.val same).symm,(congrArg Subtype.val hit).symm⟩
  · rintro ⟨i,hi,leftAt,rightAt⟩
    refine ⟨edge d x y,(edgeSet_mem d s t _).mpr ⟨i,hi,?_⟩,
      ((stage d trans).edge_token X Y X Y).mpr ⟨rfl,rfl⟩⟩
    rw [leftAt,rightAt]

theorem graph_union (d p q x y : V) : graph E d (p∪q) x y ↔ graph E d p x y ∨ graph E d q x y := by
  simp only [graph,mem_union_iff,or_and_right,exists_or]

theorem realize_extension {d g p s t a b n : V} (trans : IsTransitive d)
    (inside : p∈arena d g) (old : Represents d p s t) (left : Tuple d a n) (right : Tuple d b n)
    (extendPairs : ∀ x∈d, ∀ y∈d, Pairs s t x y → Pairs a b x y) :
    ∃ h, h∈arena d g ∧ p⊆h ∧ Represents d h a b := by
  refine ⟨p∪edgeSet d a b,extend_in_arena inside (edgeSet_bounded left right),?_,?_⟩
  · exact fun x hx => mem_union_iff.mpr (.inl hx)
  · intro x hx y hy
    rw [graph_union,old x hx y hy,edgeSet_rep trans left right x hx y hy]
    exact ⟨fun h => h.elim (extendPairs x hx y hy) id,Or.inr⟩

end I0_387Native.NativePositions
