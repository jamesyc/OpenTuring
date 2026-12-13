module
public import OpenTuring.SetTheory.Forcing.Rank.Limit

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.SetTheory
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def coordinateDef : SetTheorySemisentence 3 :=
  “e p i. ∃ v q, !value.dfn v p i ∧ !restrict.dfn q p i ∧ !kpair.dfn e q v”

theorem coordinate_defines : ℒₛₑₜ-function₂[V] coordinate via coordinateDef := .mk fun v => by
  simp [coordinateDef,coordinate,value.defined.iff,restrict.defined.iff,kpair.defined.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

def supportDef : SetTheorySemisentence 3 :=
  “cuts height p. ∀ α ∈ cuts, !IsOrdinal.dfn α → !isSubsetOf α height → ∃ b ∈ α,
    ∀ i ∈ α, i ∉ b → ∃ x, !value.dfn x p i ∧ !isEmpty x”

theorem support_defines : ℒₛₑₜ-relation₃[V] Support via supportDef := by
  have empty : Defined (fun a : Fin 1 → V => a 0 = ∅) isEmpty :=
    .mk fun a => by simpa [isEmpty,SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := a 0))
  exact .mk fun v => by simp [supportDef,Support,IsOrdinal.defined.iff,Subset.defined_isSubsetOf.iff,
    value.defined.iff,empty.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

def limitPosetDef : SetTheorySemisentence 4 :=
  “out steps cuts height. ∀ p, p ∈ out ↔ !IsFunction.dfn p ∧ !domain.dfn height p ∧
    (∀ i ∈ height, ∃ e D, !coordinateDef e p i ∧ !value.dfn D steps i ∧ e ∈ D) ∧ !supportDef cuts height p”

theorem limitPoset_defines : ℒₛₑₜ-function₃[V] limitPoset via limitPosetDef := by
  have test (steps cuts height p : V) : p ∈ limitPoset steps cuts height ↔ IsFunction p ∧ height = domain p ∧
      (∀ i ∈ height, coordinate p i ∈ value steps i) ∧ Support cuts height p :=
    mem_limit.trans ⟨fun h => ⟨h.fn,h.length.symm,h.legal,h.support⟩,fun h => ⟨h.1,h.2.1.symm,h.2.2.1,h.2.2.2⟩⟩
  refine .mk fun v => ?_
  rw [mem_ext_iff]
  simp [limitPosetDef,IsFunction.defined.iff,domain.defined.iff,value.defined.iff,
    coordinate_defines.iff,support_defines.iff,test,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

def limitOrderDef : SetTheorySemisentence 5 :=
  “out steps orders cuts height. ∃ P, !limitPosetDef P steps cuts height ∧ ∀ e, e ∈ out ↔
    ∃ p ∈ P, ∃ q ∈ P, !kpair.dfn e p q ∧ ∀ i ∈ height, ∃ u v o, !coordinateDef u p i ∧
      !coordinateDef v q i ∧ !value.dfn o orders i ∧ ∃ x ∈ o, !kpair.dfn x u v”

theorem limitOrder_defines : Defined (fun v : Fin 5 → V => v 0 = limitOrder (v 1) (v 2) (v 3) (v 4)) limitOrderDef := by
  refine .mk fun v => ?_
  rw [mem_ext_iff]
  simp [limitOrderDef,limitPoset_defines.iff,coordinate_defines.iff,kpair.defined.iff,value.defined.iff,
    mem_limitOrder,Refines,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

end OpenTuring.SetTheory.Forcing.Iteration
