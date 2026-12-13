module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassElementarity
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Rule

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.Theory.I0.Iteration OpenTuring.FirstOrder.MembershipFragment
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Bounded descriptions of the two-element set and Kuratowski pair
work in a transitive stage without requiring any closure operations there. -/
private def twoDef : SetTheorySemisentence 3 :=
  “p x y. x ∈ p ∧ y ∈ p ∧ ∀ z ∈ p, z = x ∨ z = y”

private theorem two_defines : Defined (fun v : Fin 3 → V => v 0 = ({v 1,v 2} : V)) twoDef := by
  refine .mk fun v => ?_
  simp [twoDef]
  constructor
  · rintro ⟨x,y,only⟩
    apply mem_ext_iff.mpr
    intro z
    simp only [mem_insert,mem_singleton_iff]
    exact ⟨only z,fun h => h.elim (fun e => e.symm ▸ x) (fun e => e.symm ▸ y)⟩
  · intro eq
    simp [eq]

def pairDef : SetTheorySemisentence 3 :=
  “p x y. ∃ u ∈ p, ∃ v ∈ p, !twoDef u x x ∧ !twoDef v x y ∧ !twoDef p u v”

theorem pair_defines : Defined (fun v : Fin 3 → V => v 0 = (⟨v 1,v 2⟩ₖ : V)) pairDef := by
  refine .mk fun v => ?_
  simp [pairDef,two_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const,kpair]
  exact ⟨fun h => h.2.2,fun eq => ⟨by rw [eq]; simp,by rw [eq]; simp,eq⟩⟩

def edgeDef : SetTheorySemisentence 3 := “u w i. ∃ p ∈ u, !pairDef p w i”

theorem edge_defines : Defined (fun v : Fin 3 → V => (⟨v 1,v 2⟩ₖ : V) ∈ v 0) edgeDef :=
  .mk fun v => by simp [edgeDef,pair_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

private def prefixDef : SetTheorySemisentence 4 :=
  “W i u v. ∀ t ∈ i, ∀ w ∈ W, !edgeDef u w t ↔ !edgeDef v w t”

private theorem prefix_defines : ℒₛₑₜ-relation₄[V] PrefixAgreement via prefixDef :=
  .mk fun v => by simp [prefixDef,PrefixAgreement,edge_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

private def rowDef : SetTheorySemisentence 4 := “W u i a. ∀ w ∈ W, w ∈ a ↔ !edgeDef u w i”

private theorem row_defines : ℒₛₑₜ-relation₄[V] TableRow via rowDef :=
  .mk fun v => by simp [rowDef,TableRow,edge_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

def tripleDef : SetTheorySemisentence 4 :=
  “r i v a. ∃ p ∈ r, ∃ s ∈ p, ∃ q ∈ s, !pairDef p q a ∧ !pairDef q i v”

theorem triple_defines : Defined (fun v : Fin 4 → V => (⟨⟨v 1,v 2⟩ₖ,v 3⟩ₖ : V) ∈ v 0) tripleDef := by
  refine .mk fun v => ?_
  simp [tripleDef,pair_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]
  intro _
  exact ⟨{(⟨v 1,v 2⟩ₖ : V)},by simp [kpair],by simp⟩

private def moveDef : SetTheorySemisentence 6 :=
  “W C r i u a. ∃ v ∈ C, !tripleDef r i v a ∧ !prefixDef W i u v”

private theorem move_defines : Defined (fun v : Fin 6 → V => TableMove (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) moveDef :=
  .mk fun v => by simp [moveDef,TableMove,triple_defines.iff,prefix_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

def solvesTableDef : SetTheorySemisentence 4 :=
  “W C γ r. (∀ i ∈ γ, ∀ u ∈ C, ∃ a ∈ C, !moveDef W C r i u a) →
    ∃ u ∈ C, ∀ i ∈ γ, ∃ a ∈ C, !rowDef W u i a ∧ !moveDef W C r i u a”

theorem solvesTable_defines : ℒₛₑₜ-relation₄[V] SolvesTable via solvesTableDef :=
  .mk fun v => by simp [solvesTableDef,SolvesTable,row_defines.iff,move_defines.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

theorem ball_bound {n : Nat} (t : SetTheorySemiterm Empty n) {p : SetTheorySemisentence (n+1)}
    (h : ℬ[∈, ℒₛₑₜ].Closure p) : ℬ[∈, ℒₛₑₜ].Closure (Semiformula.ballMem t p) :=
  .ball (R := Semiformula.Operator.Mem.mem) (Set.mem_singleton _) (Rew.bShift_positive t) h

theorem bex_bound {n : Nat} (t : SetTheorySemiterm Empty n) {p : SetTheorySemisentence (n+1)}
    (h : ℬ[∈, ℒₛₑₜ].Closure p) : ℬ[∈, ℒₛₑₜ].Closure (Semiformula.bexsMem t p) :=
  .bexs (R := Semiformula.Operator.Mem.mem) (Set.mem_singleton _) (Rew.bShift_positive t) h

theorem imp_bound {n} {p q : SetTheorySemisentence n} (hp : ℬ[∈, ℒₛₑₜ].Closure p)
    (hq : ℬ[∈, ℒₛₑₜ].Closure q) : ℬ[∈, ℒₛₑₜ].Closure (p 🡒 q) := .or hp.neg hq

private theorem iff_bound {n} {p q : SetTheorySemisentence n} (hp : ℬ[∈, ℒₛₑₜ].Closure p)
    (hq : ℬ[∈, ℒₛₑₜ].Closure q) : ℬ[∈, ℒₛₑₜ].Closure (p 🡘 q) := .and (imp_bound hp hq) (imp_bound hq hp)

local macro "table_bounded" : tactic => `(tactic|
  repeat' first | assumption | (solve | apply Bounding.Closure.rew; assumption) | apply ball_bound | apply bex_bound | apply iff_bound | apply imp_bound |
    apply Bounding.Closure.and | apply Bounding.Closure.or | apply Bounding.Closure.rew |
    exact Bounding.Closure.rel _ _ | exact Bounding.Closure.nrel _ _)

attribute [local irreducible] twoDef pairDef edgeDef prefixDef rowDef tripleDef moveDef

theorem pair_bounded : ℬ[∈, ℒₛₑₜ].Closure pairDef := by
  have h : ℬ[∈, ℒₛₑₜ].Closure twoDef := by unfold twoDef; table_bounded
  unfold pairDef
  table_bounded

theorem edge_bounded : ℬ[∈, ℒₛₑₜ].Closure edgeDef := by
  have := pair_bounded
  unfold edgeDef
  table_bounded

theorem triple_bounded : ℬ[∈, ℒₛₑₜ].Closure tripleDef := by
  have := pair_bounded
  unfold tripleDef
  table_bounded

theorem solvesTable_bounded : ℬ[∈, ℒₛₑₜ].Closure solvesTableDef := by
  have h₃ := edge_bounded
  have h₄ : ℬ[∈, ℒₛₑₜ].Closure prefixDef := by unfold prefixDef; table_bounded
  have h₅ : ℬ[∈, ℒₛₑₜ].Closure rowDef := by unfold rowDef; table_bounded
  have h₆ := triple_bounded
  have h₇ : ℬ[∈, ℒₛₑₜ].Closure moveDef := by unfold moveDef; table_bounded
  unfold solvesTableDef
  table_bounded

/-- The parameters are the lower rank, its carrier, and the length.
The offending rule is existentially quantified rather than named. -/
def badRuleDef : SetTheorySemisentence 3 := “W C γ. ∃ r, ¬!solvesTableDef W C γ r”

attribute [local instance] stageSetStructure

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem bounded_set_absolute {D : V} (tr : IsTransitive D) {n : Nat} {φ : SetTheorySemisentence n}
    (bounded : ℬ[∈, ℒₛₑₜ].Closure φ) (v : Fin n → Domain (fun x y : V => x ∈ y) D) :
    φ.Evalb v ↔ φ.Evalb (Subtype.val ∘ v) := by
  let inc : Domain (fun x y : V => x ∈ y) D ↪ₛ[ℒₛₑₜ] V :=
    { toFun := Subtype.val
      func' := fun symbol _ => nomatch symbol
      rel' := by intro _ r args h; cases r with
                  | eq => exact congrArg Subtype.val h
                  | mem => exact h
      rel_inv' := by intro _ r args h; cases r with
                      | eq => exact Subtype.ext h
                      | mem => exact h
      toFun_inj := Subtype.val_injective }
  letI : (ℬ[∈, ℒₛₑₜ]).IsInitial inc :=
    { operator_iff := by
        intro R h x y
        change R ∈ ({Semiformula.Operator.Mem.mem} : Set (Semiformula.Operator ℒₛₑₜ 2)) at h
        have same := Set.mem_singleton_iff.mp h
        subst R
        simp only [Tarski.Structure.Mem.mem]; rfl
      initial := by
        intro R h x y inside
        change R ∈ ({Semiformula.Operator.Mem.mem} : Set (Semiformula.Operator ℒₛₑₜ 2)) at h
        have same := Set.mem_singleton_iff.mp h
        subst R
        have mem : y ∈ x.val := (Tarski.Structure.Mem.mem (L := ℒₛₑₜ) y (inc x)).mp inside
        exact ⟨⟨y,tr.transitive _ x.property _ mem⟩,rfl⟩ }
  have same : inc ∘ v = Subtype.val ∘ v := rfl
  simpa only [Semiformula.Evalb.eq_1,Empty.eq_elim,same] using Bounding.bounded_absolute inc bounded v Empty.elim

/-- Seriality and absence of a branch are absolute for each particular
rule in a transitive stage containing the three parameters. -/
theorem bad_rule_in_stage {D : V} (tr : IsTransitive D) (W C γ : Domain (fun x y : V => x ∈ y) D) :
    (lower badRuleDef id Empty.elim).eval (domainMem D) ![W,C,γ] ↔
      ∃ r ∈ D, ¬SolvesTable W.val C.val γ.val r := by
  have quoted := lower_eval badRuleDef id Empty.elim ![W,C,γ]
  have localLaw (r : Domain (fun x y : V => x ∈ y) D) :
      solvesTableDef.Evalb ![W,C,γ,r] ↔ SolvesTable W.val C.val γ.val r.val := by
    have abs := bounded_set_absolute tr solvesTable_bounded ![W,C,γ,r]
    have env : Subtype.val ∘ ![W,C,γ,r] = ![W.val,C.val,γ.val,r.val] := by
      simp [Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]
    rw [env] at abs
    exact abs.trans (solvesTable_defines.iff _)
  change (lower badRuleDef id Empty.elim).eval (fun a b : Domain (fun x y : V => x ∈ y) D => a ∈ b) ![W,C,γ] ↔ _
  have read : (lower badRuleDef id Empty.elim).eval (· ∈ ·) ![W,C,γ] ↔ badRuleDef.Evalb ![W,C,γ] := by
    simpa only [Function.comp_id,Empty.eq_elim,Semiformula.Evalb.eq_1] using quoted
  rw [read]
  have decode : badRuleDef.Evalb ![W,C,γ] ↔ ∃ r : Domain (fun x y : V => x ∈ y) D, ¬solvesTableDef.Evalb ![W,C,γ,r] := by
    simp [badRuleDef,Semiformula.Evalb.eq_1,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]
  exact decode.trans ⟨fun ⟨r,h⟩ => ⟨r.val,r.property,fun good => h ((localLaw r).mpr good)⟩,
    fun ⟨r,hr,h⟩ => ⟨⟨r,hr⟩,fun good => h ((localLaw _).mp good)⟩⟩

end OpenTuring.Theory.I0.Iteration.InverseReflection
