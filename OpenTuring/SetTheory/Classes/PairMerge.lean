module
public import OpenTuring.SetTheory.Classes.FiniteCompiler

@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

/-! Compress the last two coordinates of an arbitrary internally coded
formula. Only the fixed pair-projection formulas use external syntax. -/
namespace OpenTuring.SetTheory.Classes.PairMerge
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes
open OpenTuring.SetTheory.Classes.FiniteGame FiniteCompiler SequenceInsert WordInsert

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def guard {d : V} (C : PairCoding (fun x y : {x : V // x ∈ d} => x.val ∈ y.val)) : Formula 3 :=
  andF (C.left.rename (two 0 2)) (C.right.rename (two 0 1))

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem guard_eval {d : V} (C : PairCoding (fun x y : {x : V // x ∈ d} => x.val ∈ y.val))
    (v : Fin 3 → {x : V // x ∈ d}) :
    boundedEval d (guard C) (fun i => (v i).val) ↔ v 0 = C.pair (v 2) (v 1) := by
  rw [boundedEval_typed,guard,and_eval,Formula.rename_eval,Formula.rename_eval]
  have first : v ∘ two 0 2 = two (v 0) (v 2) := by funext i; cases i using Fin.cases <;> rfl
  have second : v ∘ two 0 1 = two (v 0) (v 1) := by funext i; cases i using Fin.cases <;> rfl
  rw [first,second]
  exact C.graphs _ _ _

noncomputable def slots (n : V) : Fin 3 → V := ![n,succ n,succ (succ n)]

private theorem three {P : Fin 3 → Prop} (a : P 0) (b : P 1) (c : P 2) : ∀ i, P i := by
  intro i
  cases i using Fin.cases with
  | zero => exact a
  | succ i =>
    cases i using Fin.cases with
    | zero => exact b
    | succ i =>
      have eq : i = 0 := Subsingleton.elim _ _
      subst i
      exact c

theorem slots_bounded (n : V) : ∀ i, slots n i ∈ succ (succ (succ n)) := by
  apply three
  · exact mem_succ_iff.mpr (.inr (mem_succ_iff.mpr (.inr (mem_succ_self n))))
  · exact mem_succ_iff.mpr (.inr (mem_succ_self (succ n)))
  · exact mem_succ_self (succ (succ n))

theorem read_three {d u n c y x : V} (tuple : Tuple d u n) :
    (fun i => znth (((u ⁀' c) ⁀' y) ⁀' x) (slots n i)) = ![c,y,x] := by
  have len₁ : lh (u ⁀' c) = succ n := (tuple.1.lh_seqCons c).trans (congrArg succ tuple.2.1)
  have len₂ : lh ((u ⁀' c) ⁀' y) = succ (succ n) :=
    ((tuple.1.seqCons c).lh_seqCons y).trans (congrArg succ len₁)
  have n₁ : n ∈ lh (u ⁀' c) := len₁.symm ▸ mem_succ_self n
  have n₂ : n ∈ lh ((u ⁀' c) ⁀' y) := len₂.symm ▸ mem_succ_iff.mpr (.inr (mem_succ_self n))
  have sn₂ : succ n ∈ lh ((u ⁀' c) ⁀' y) := len₂.symm ▸ mem_succ_self (succ n)
  funext i
  apply three (i := i)
  · change znth (((u ⁀' c) ⁀' y) ⁀' x) n = c
    rw [append_read ((tuple.1.seqCons c).seqCons y) n₂,
      append_read (tuple.1.seqCons c) n₁,←tuple.2.1,append_last tuple.1]
  · change znth (((u ⁀' c) ⁀' y) ⁀' x) (succ n) = y
    rw [append_read ((tuple.1.seqCons c).seqCons y) sn₂,←len₁,append_last (tuple.1.seqCons c)]
  · change znth (((u ⁀' c) ⁀' y) ⁀' x) (succ (succ n)) = x
    rw [←len₂,append_last ((tuple.1.seqCons c).seqCons y)]

theorem insert_three {d u n c y x : V} (tuple : Tuple d u n) (nNat : n ∈ (ω : V)) :
    Inserts n c ((u ⁀' y) ⁀' x) (((u ⁀' c) ⁀' y) ⁀' x) := by
  have original : Inserts n c u (u ⁀' c) := tuple.2.1 ▸ insert_last u c tuple.1
  have first := original.append nNat (tuple.2.1.symm ▸ nNat) tuple.1 (tuple.2.1.symm ▸ subset_refl n) y
  have len : lh (u ⁀' y) = succ n := (tuple.1.lh_seqCons y).trans (congrArg succ tuple.2.1)
  have bound : n ⊆ lh (u ⁀' y) := len.symm ▸ (fun z hz => mem_succ_iff.mpr (.inr hz))
  exact first.append nNat (len.symm ▸ ω_succ_closed nNat) (tuple.1.seqCons y) bound x

/-- A native word of arity `n+2` has a native word of arity `n+1`
with the indicated satisfaction equation, for every model natural `n`. -/
theorem merge {d word index n : V}
    (C : PairCoding (fun x y : {x : V // x ∈ d} => x.val ∈ y.val))
    (nNat : n ∈ (ω : V)) (node : FormulaNodeAt word index (succ (succ n))) :
    ∃ merged root, FormulaNodeAt merged root (succ n) ∧
      ∀ u, Tuple d u n → ∀ x y : {x : V // x ∈ d},
        (Satisfies d merged root (u ⁀' (C.pair x y).val) ↔
          Satisfies d word index ((u ⁀' y.val) ⁀' x.val)) := by
  obtain ⟨shifted,shift⟩ := insertsWord_exists n word
  have shiftedNode : FormulaNodeAt shifted index (succ (succ (succ n))) :=
    ⟨shift.wellFormed node.formed,shift.length.symm ▸ node.indexMem,
      (shift.fields node.indexMem).1.trans (congrArg succ node.arityEq)⟩
  obtain ⟨withGuard,gi,guardPrefix,guardNode,guardTruth⟩ :=
    compile (guard C) shifted (succ (succ (succ n))) (slots n) shiftedNode.formed
      (ω_succ_closed (ω_succ_closed (ω_succ_closed nNat))) (slots_bounded n)
  have shiftedThere := node_transfer guardPrefix guardNode.formed shiftedNode
  obtain ⟨both,bi,bothPrefix,bothNode,bothTruth⟩ := conjunction guardNode shiftedThere
  obtain ⟨one,oneTruth⟩ := FormulaNodeAt.append_ex (ω_succ_closed (ω_succ_closed nNat)) bothNode
  obtain ⟨out,outTruth⟩ := FormulaNodeAt.append_ex (ω_succ_closed nNat) one
  refine ⟨_,_,out,?_⟩
  intro u tuple x y
  let code := C.pair x y
  have body (a b : {z : V // z ∈ d}) :
      Satisfies d both bi (((u ⁀' code.val) ⁀' b.val) ⁀' a.val) ↔
        code = C.pair a b ∧ Satisfies d word index ((u ⁀' b.val) ⁀' a.val) := by
    have longTuple := ((tuple.append code.property).append b.property).append a.property
    have guardSem := guardTruth d _ longTuple
    rw [read_three tuple] at guardSem
    have env : ![code.val,b.val,a.val] = (fun i => (![code,b,a] i).val) := by
      funext i
      apply three (i := i) <;> rfl
    rw [env] at guardSem
    have guardEq := guardSem.trans (guard_eval C ![code,b,a])
    have shorter := (tuple.append b.property).append a.property
    have smaller : n ⊆ nodeArity word index := by
      rw [node.arityEq]
      exact fun z hz => mem_succ_iff.mpr (.inr (mem_succ_iff.mpr (.inr hz)))
    have oldTruth := inserted_satisfaction nNat code.property node.formed shift node.indexMem smaller
      (node.arityEq.symm ▸ shorter) (insert_three tuple nNat)
    exact (bothTruth d _ longTuple).trans (guardEq.and
      ((guardPrefix.satisfaction shiftedNode.formed guardNode.formed shiftedNode.indexMem).symm.trans oldTruth.symm))
  rw [outTruth (tuple.append code.property)]
  constructor
  · rintro ⟨b,bd,holds⟩
    obtain ⟨a,ad,holds⟩ := (oneTruth ((tuple.append code.property).append bd)).mp holds
    obtain ⟨eq,holds⟩ := (body ⟨a,ad⟩ ⟨b,bd⟩).mp holds
    obtain ⟨eqx,eqy⟩ := C.injective eq
    have ex : x.val = a := congrArg Subtype.val eqx
    have ey : y.val = b := congrArg Subtype.val eqy
    change Satisfies d word index ((u ⁀' b) ⁀' a) at holds
    rwa [←ex,←ey] at holds
  · intro holds
    refine ⟨y.val,y.property,(oneTruth ((tuple.append code.property).append y.property)).mpr ?_⟩
    exact ⟨x.val,x.property,(body x y).mpr ⟨rfl,holds⟩⟩

end OpenTuring.SetTheory.Classes.PairMerge
