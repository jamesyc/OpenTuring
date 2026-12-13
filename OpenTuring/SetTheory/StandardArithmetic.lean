module

public import OpenTuring.SetTheory.Arithmetic.Internal
public import OpenTuring.SetTheory.StandardNaturals


/-! Extraction of ordinary natural numbers from the internal recursion graphs
in the cumulative set hierarchy, and construction of graphs for standard
finite recursions. -/

@[expose] public section

namespace OpenTuring.SetTheory.Standard
open OpenTuring.SetTheory.Arithmetic

abbrev memSet (x y : ZFSet.{0}) : Prop := x ∈ y

theorem empty_eq {x : ZFSet.{0}} (h : Empty memSet x) : x = natSet 0 :=
  (ZFSet.eq_empty x).mpr h

theorem succ_eq {x y : ZFSet.{0}} (h : Succ memSet x y) : y = insert x x := by
  ext t
  simpa only [ZFSet.mem_insert_iff, or_comm] using h t

theorem numeral_eq {n : Nat} {x} (h : Numeral memSet n x) : x = natSet n := by
  induction n generalizing x with
  | zero => exact empty_eq h
  | succ n ih =>
    obtain ⟨y, hy, hs⟩ := h
    rw [succ_eq hs, ih hy]
    rfl

theorem mem_of_lt {m n : Nat} (h : m < n) : natSet m ∈ natSet n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h' | rfl
    · exact ZFSet.mem_insert_of_mem _ (ih h')
    · exact ZFSet.mem_insert _ _

theorem natSet_injective : Function.Injective natSet := by
  intro m n e
  rcases lt_trichotomy m n with h | h | h
  · exact False.elim (ZFSet.mem_irrefl _ (e ▸ mem_of_lt h))
  · exact h
  · exact False.elim (ZFSet.mem_irrefl _ (e ▸ mem_of_lt h))

private theorem inductive_omega : Inductive memSet natSetOmega := by
  refine ⟨⟨natSet 0, fun z => ZFSet.notMem_empty z, ZFSet.mem_range_self 0⟩, ?_⟩
  intro t ht
  obtain ⟨n, rfl⟩ := ZFSet.mem_range.mp ht
  refine ⟨natSet (n+1), ?_, ZFSet.mem_range_self (n+1)⟩
  intro z
  exact ZFSet.mem_insert_iff.trans or_comm

theorem natObject_value {x} (hx : NatObject memSet x) : ∃ n, x = natSet n := by
  obtain ⟨w, hw, hx⟩ := hx
  obtain ⟨n, hn⟩ := ZFSet.mem_range.mp (hw.2 natSetOmega inductive_omega x hx)
  exact ⟨n, hn.symm⟩

theorem at_unique {f dom x a b} (hf : FunctionOn memSet f dom) (hx : memSet x dom)
    (ha : At memSet f x a) (hb : At memSet f x b) : a = b := by
  obtain ⟨c, _, h⟩ := hf.1 x hx
  exact (h a ha).trans (h b hb).symm

private theorem trace_at {f : ZFSet.{0}} {k : Nat} {v : Nat → ZFSet.{0}}
    (hf : FunctionOn memSet f (natSet (k+1)))
    (hz : At memSet f (natSet 0) (v 0))
    (hs : ∀ i < k, ∃ x y, At memSet f (natSet i) x ∧ At memSet f (natSet (i+1)) y ∧
        (x = v i → y = v (i+1))) : At memSet f (natSet k) (v k) := by
  suffices ∀ j ≤ k, At memSet f (natSet j) (v j) from this k (by omega)
  intro j
  induction j with
  | zero => intro _; exact hz
  | succ j ih =>
    intro hj
    obtain ⟨x, y, hx, hy, e⟩ := hs j (by omega)
    have ex := at_unique hf (mem_of_lt (show j < k+1 by omega)) hx (ih (by omega))
    exact e ex ▸ hy

theorem add_value {a b : Nat} {c} (h : OpenTuring.SetTheory.Arithmetic.Add memSet (natSet a) (natSet b) c) :
    c = natSet (a+b) := by
  obtain ⟨_, _, _, z, dom, f, hz, hd, hf, h0, hk, _, hs⟩ := h
  have ez := empty_eq hz
  have ed : dom = natSet (b+1) := succ_eq hd
  subst z dom
  have atEnd := trace_at (v := fun i => natSet (a+i)) hf h0 (by
    intro i hi
    obtain ⟨j, x, y, hj, hx, hy, hxy⟩ := hs _ (mem_of_lt hi)
    have ej : j = natSet (i+1) := succ_eq hj
    subst j
    refine ⟨x, y, hx, hy, ?_⟩
    intro ex
    rw [succ_eq hxy, ex]
    rfl)
  exact at_unique hf (mem_of_lt (Nat.lt_succ_self b)) hk atEnd

theorem mul_value {a b : Nat} {c} (h : OpenTuring.SetTheory.Arithmetic.Mul memSet (natSet a) (natSet b) c) :
    c = natSet (a*b) := by
  obtain ⟨_, _, _, z, dom, f, hz, hd, hf, h0, hk, _, hs⟩ := h
  have ez := empty_eq hz
  have ed : dom = natSet (b+1) := succ_eq hd
  subst z dom
  have atEnd := trace_at (v := fun i => natSet (a*i)) hf h0 (by
    intro i hi
    obtain ⟨j, x, y, hj, hx, hy, hxy⟩ := hs _ (mem_of_lt hi)
    have ej : j = natSet (i+1) := succ_eq hj
    subst j
    refine ⟨x, y, hx, hy, ?_⟩
    intro ex
    rw [ex] at hxy
    simpa only [Nat.mul_succ] using add_value hxy)
  exact at_unique hf (mem_of_lt (Nat.lt_succ_self b)) hk atEnd

theorem bits_value {bit : Bool} {x y} (h : BitCons memSet bit x y) :
    ∃ n, x = natSet n ∧ y = natSet (bit.toNat + 2*n) := by
  obtain ⟨b, two, twice, hb, htwo, hm, ha⟩ := h
  obtain ⟨n, rfl⟩ := natObject_value hm.2.1
  have eb := numeral_eq hb
  have et := numeral_eq htwo
  subst b two
  have ep := mul_value hm
  subst twice
  exact ⟨n, rfl, by cases bit <;> exact add_value ha⟩

theorem empty_natSet : Empty memSet (natSet 0) := ZFSet.notMem_empty

theorem succ_natSet (n : Nat) : Succ memSet (natSet n) (natSet (n + 1)) :=
  fun _ => ZFSet.mem_insert_iff.trans or_comm

theorem numeral_natSet (n : Nat) : Numeral memSet n (natSet n) := by
  induction n with
  | zero => exact empty_natSet
  | succ n ih => exact ⟨natSet n, ih, succ_natSet n⟩

theorem mem_natSet_iff (x : ZFSet.{0}) (n : Nat) :
    memSet x (natSet n) ↔ ∃ i < n, x = natSet i := by
  induction n with
  | zero => simp [natSet, memSet]
  | succ n ih =>
    rw [succ_natSet n, ih]
    constructor
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
      · exact ⟨n, Nat.lt_succ_self n, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
      · exact Or.inl ⟨i, lt, rfl⟩
      · exact Or.inr rfl

theorem natObject_natSet (n : Nat) : NatObject memSet (natSet n) := by
  refine ⟨natSetOmega, ⟨inductive_omega, ?_⟩, ZFSet.mem_range_self n⟩
  intro a ind x hx
  obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hx
  clear hx
  induction i with
  | zero =>
    obtain ⟨z, hz, hza⟩ := ind.1
    simpa only [empty_eq hz] using hza
  | succ i ih =>
    obtain ⟨y, hy, hya⟩ := ind.2 (natSet i) ih
    simpa only [show y = natSet (i + 1) from succ_eq hy] using hya

private theorem pair_eq {x y p : ZFSet.{0}} (h : Pair memSet x y p) : p = {x, y} := by
  ext z
  exact (h z).trans ZFSet.mem_pair.symm

private theorem orderedPair_iff (x y p : ZFSet.{0}) :
    OrderedPair memSet x y p ↔ p = ZFSet.pair x y := by
  constructor
  · rintro ⟨xx, xy, hxx, hxy, hp⟩
    simpa only [pair_eq hxx, pair_eq hxy, ZFSet.pair, ZFSet.pair_eq_singleton] using pair_eq hp
  · rintro rfl
    refine ⟨{x}, {x, y}, ?_, fun _ => ZFSet.mem_pair, fun _ => ZFSet.mem_pair⟩
    intro z
    simp [memSet]

/-- The graph of a function on a finite ordinal. -/
noncomputable def finiteGraph (n : Nat) (value : Fin n → ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.range fun i : Fin n => ZFSet.pair (natSet i) (value i)

theorem at_finiteGraph_iff {n : Nat} {value : Fin n → ZFSet.{0}} {x y : ZFSet.{0}} :
    At memSet (finiteGraph n value) x y ↔ ∃ i : Fin n, x = natSet i ∧ y = value i := by
  constructor
  · rintro ⟨p, hp, pair⟩
    obtain ⟨i, hi⟩ := ZFSet.mem_range.mp hp
    exact ⟨i, ZFSet.pair_inj.mp (((orderedPair_iff x y p).mp pair).symm.trans hi.symm)⟩
  · rintro ⟨i, rfl, rfl⟩
    exact ⟨_, ZFSet.mem_range_self i, (orderedPair_iff ..).mpr rfl⟩

theorem functionOn_finiteGraph (n : Nat) (value : Fin n → ZFSet.{0}) :
    FunctionOn memSet (finiteGraph n value) (natSet n) := by
  constructor
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := (mem_natSet_iff x n).mp hx
    refine ⟨value ⟨i, hi⟩, at_finiteGraph_iff.mpr ⟨⟨i, hi⟩, rfl, rfl⟩, ?_⟩
    intro y hy
    obtain ⟨j, hj, rfl⟩ := at_finiteGraph_iff.mp hy
    exact congrArg value (Fin.ext (natSet_injective hj.symm))
  · intro p hp
    obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hp
    exact ⟨natSet i, value i, mem_of_lt i.isLt, (orderedPair_iff ..).mpr rfl⟩

theorem at_finiteGraph {n : Nat} (value : Fin n → ZFSet.{0}) (i : Fin n) :
    At memSet (finiteGraph n value) (natSet i) (value i) :=
  at_finiteGraph_iff.mpr ⟨i, rfl, rfl⟩

theorem add_natSet (a b : Nat) : Add memSet (natSet a) (natSet b) (natSet (a + b)) := by
  let value : Fin (b + 1) → ZFSet.{0} := fun i => natSet (a + i)
  refine ⟨natObject_natSet _, natObject_natSet _, natObject_natSet _,
    natSet 0, natSet (b + 1), finiteGraph (b + 1) value, empty_natSet, succ_natSet b,
    functionOn_finiteGraph _ _, at_finiteGraph value ⟨0, by omega⟩,
    at_finiteGraph value ⟨b, by omega⟩, ?_, ?_⟩
  · intro i x _ hx
    obtain ⟨j, _, rfl⟩ := at_finiteGraph_iff.mp hx
    exact natObject_natSet _
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := (mem_natSet_iff i b).mp hi
    exact ⟨natSet (j + 1), _, _, succ_natSet j,
      at_finiteGraph value ⟨j, by omega⟩, at_finiteGraph value ⟨j + 1, by omega⟩,
      succ_natSet (a + j)⟩

theorem mul_natSet (a b : Nat) : Mul memSet (natSet a) (natSet b) (natSet (a * b)) := by
  let value : Fin (b + 1) → ZFSet.{0} := fun i => natSet (a * i)
  have atZero := at_finiteGraph value ⟨0, by omega⟩
  change At memSet _ _ (natSet (a * 0)) at atZero
  rw [Nat.mul_zero] at atZero
  refine ⟨natObject_natSet _, natObject_natSet _, natObject_natSet _,
    natSet 0, natSet (b + 1), finiteGraph (b + 1) value, empty_natSet, succ_natSet b,
    functionOn_finiteGraph _ _, atZero, at_finiteGraph value ⟨b, by omega⟩, ?_, ?_⟩
  · intro i x _ hx
    obtain ⟨j, _, rfl⟩ := at_finiteGraph_iff.mp hx
    exact natObject_natSet _
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := (mem_natSet_iff i b).mp hi
    refine ⟨natSet (j + 1), _, _, succ_natSet j,
      at_finiteGraph value ⟨j, by omega⟩, at_finiteGraph value ⟨j + 1, by omega⟩, ?_⟩
    simpa only [value, Nat.mul_succ] using add_natSet (a * j) a

theorem bits_natSet (bit : Bool) (n : Nat) :
    BitCons memSet bit (natSet n) (natSet (bit.toNat + 2 * n)) := by
  cases bit <;> exact ⟨_, _, _, numeral_natSet _, numeral_natSet 2,
    mul_natSet 2 n, add_natSet _ _⟩

end OpenTuring.SetTheory.Standard
