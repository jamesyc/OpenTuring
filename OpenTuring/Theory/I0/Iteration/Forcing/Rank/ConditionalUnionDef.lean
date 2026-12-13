module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.ConditionalUnion

public section

open OpenTuring.OmegaInterpretation
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.SetAssignments (at_defines at_iff_mem_kpair)
open OpenTuring.SetTheory.Graphs (atDef)
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- All row orders, names, and the family are explicit inputs, so this
formula also defines conditional unions inside a ground recursion. -/
def conditionalUnionDef : SetTheorySemisentence 9 :=
  let force := forcesBelowDef (.mem 0 1 : Formula 2)
  “out P op Q oq pr one A family. ∃ D U names cross entries pool,
     !domain.dfn D A ∧ !sUnion.dfn U D ∧ !domain.dfn names U ∧
     !prod.dfn cross names P ∧ !union.dfn entries U cross ∧ !power.dfn pool entries ∧
     ∀ z, z ∈ out ↔ ∃ c ∈ names, ∃ t ∈ P, !kpair.dfn z c t ∧ ∃ b ∈ pool,
       ∃ p n, !value.dfn p pr t ∧ !checksDef one b n ∧ !force Q oq p n family ∧
         ∃ u ∈ P, ∃ e, !kpair.dfn e c u ∧ e ∈ b ∧ !atDef op t u”

theorem conditionalUnion_defines : Defined
    (fun v : Fin 9 → V => v 0 = conditionalUnion (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
    conditionalUnionDef := by
  have force := forcesBelow_pair_defines (V := V) (.mem 0 1 : Formula 2)
  refine .mk fun v => ?_
  rw [mem_ext_iff]
  simp [conditionalUnionDef,conditionalUnion_entry,nameEntries,domain.defined.iff,sUnion.defined.iff,
    prod.defined.iff,union.defined.iff,power.defined.iff,kpair.defined.iff,value.defined.iff,
    checks_defines.iff,← checkName_iff,force.iff,Refines,OpenTuring.SetTheory.Coding.SetAssignments.at_defines.iff,at_iff_mem_kpair,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

end OpenTuring.SetTheory.Forcing
