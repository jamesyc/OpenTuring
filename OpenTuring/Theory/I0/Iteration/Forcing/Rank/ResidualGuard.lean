module
public import OpenTuring.SetTheory.Coding.CodedElementarity
public import OpenTuring.SetTheory.Rank.FoundationCollection
public import OpenTuring.SetTheory.Coding.FoundationOperations
public import OpenTuring.SetTheory.Classes.RelativeConstructibleSemantics
public import OpenTuring.SetTheory.Forcing.Rank.Below
public import OpenTuring.SetTheory.Forcing.Rank.Separative

public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.SetAssignments (at_defines at_iff_mem_kpair)
open OpenTuring.SetTheory.Graphs (atDef)
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def belowDef : SetTheorySemisentence 4 :=
  “S o p q. ∀ r ∈ S, !atDef o r p → ∃ t ∈ S, !atDef o t r ∧ !atDef o t q”

private def Compatible (S o p q : V) : Prop :=
  ∀ r ∈ S, Refines o r p → ∃ t ∈ S, Refines o t r ∧ Refines o t q

private theorem below_defines : ℒₛₑₜ-relation₄[V] Compatible via belowDef :=
  .mk fun v => by
    simp [belowDef,Compatible,Refines,OpenTuring.SetTheory.Coding.SetAssignments.at_defines.iff,at_iff_mem_kpair,
      Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

private def chainGuardDef : SetTheorySemisentence 5 :=
  “s F S o a. !OpenTuring.SetTheory.Graphs.functionGraph s S a ∧ !range.dfn F s ∧
    ∀ p ∈ F, ∀ q ∈ F, !belowDef S o p q ∨ !belowDef S o q p”

private def chainGuardExpr := OpenTuring.FirstOrder.MembershipFragment.lower chainGuardDef id Empty.elim

private theorem chainGuard_eval (s F S o a : V) :
    chainGuardExpr.eval (· ∈ ·) ![s,F,S,o,a] ↔
      s ∈ S ^ a ∧ F = range s ∧ ∀ p ∈ F, ∀ q ∈ F, Compatible S o p q ∨ Compatible S o q p := by
  have read : chainGuardExpr.eval (· ∈ ·) ![s,F,S,o,a] ↔ chainGuardDef.Evalb ![s,F,S,o,a] := by
    simpa only [chainGuardExpr,Semiformula.Evalb.eq_1,Function.comp_id,Empty.eq_elim] using
      OpenTuring.FirstOrder.MembershipFragment.lower_eval (V := V) chainGuardDef id Empty.elim ![s,F,S,o,a]
  apply read.trans
  simp [chainGuardDef,OpenTuring.SetTheory.Graphs.functionGraph_defines.iff,range.defined.iff,below_defines.iff,
    Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

variable [Countable V] {P Q o oq π one : V}
variable (tr : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, Refines o a b → Refines o b c → Refines o a c)
variable (rf : ∀ p ∈ P, Refines o p p)
variable (tQ : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines oq a b → Refines oq b c → Refines oq a c)
variable (rQ : ∀ p ∈ Q, Refines oq p p) (inQ : one ∈ Q) (topQ : ∀ p ∈ Q, Refines oq p one)
variable (fn : π ∈ Q ^ P)
variable (mono : ∀ p ∈ P, ∀ r ∈ P, Refines o r p → Refines oq (value π r) (value π p))
variable (lift : ∀ p ∈ P, ∀ q ∈ Q, Refines oq q (value π p) → ∃ r ∈ P, Refines o r p ∧ value π r = q)

include tr rf fn mono lift in
/-- One condition from the prefix generic decides the typed range and
pairwise comparability of the selected full conditions. Comparability
is read against all full generics with the same prefix. -/
theorem residual_chain_guard (α : Ordinal V) (H : GroundGeneric Q (Refines oq))
    (chain : GenericExtension tQ H rQ)
    (typed : letI := generic_extension_zf tQ H rQ inQ topQ
      chain ∈ (quotientPoset tQ rQ H P π one) ^ (check tQ H rQ one α.val))
    (descending : letI := generic_extension_zf tQ H rQ inQ topQ
      let S := quotientPoset tQ rQ H P π one
      let f := check tQ H rQ one
      ∀ i ∈ f α.val, ∀ k ∈ i, Refines (separativeOrder S (f o)) (value chain i) (value chain k)) :
    ∃ s family guard : V, H.holds guard ∧ (genericNameModel tQ H rQ).val s = chain ∧
      ∀ K : GroundGeneric Q (Refines oq), K.holds guard →
        letI := generic_extension_zf tQ K rQ inQ topQ
        let N := genericNameModel tQ K rQ
        let f := check tQ K rQ one
        let selected := fun p : V => f p ∈ N.val family
        let implies := fun p q : V => ∀ G : GroundGeneric P (Refines o),
          (∀ u, K.holds u ↔ u ∈ Q ∧ ∃ r, G.holds r ∧ Refines oq (value π r) u) → G.holds p → G.holds q
        N.val s ∈ f P ^ f α.val ∧ N.val family = range (N.val s) ∧
          (∀ p ∈ P, selected p → K.holds (value π p)) ∧
          ∀ p ∈ P, ∀ q ∈ P, selected p → selected q → implies p q ∨ implies q p := by
  letI := generic_extension_zf tQ H rQ inQ topQ
  let N := genericNameModel tQ H rQ
  let j := checkEmbedding tQ H rQ inQ topQ
  let S := quotientPoset tQ rQ H P π one
  let extα := (j.map_ordinal α.val α.ordinal).toOrdinal
  obtain ⟨s,his⟩ := N.onto chain
  obtain ⟨F,hF⟩ := N.onto (range chain)
  let v : Fin 5 → V := ![s,F,quotientName P π one,checkName one o,checkName one α.val]
  have reads (K : GroundGeneric Q (Refines oq)) :
      letI := generic_extension_zf tQ K rQ inQ topQ
      let I := genericNameModel tQ K rQ
      let U := quotientPoset tQ rQ K P π one
      let f := check tQ K rQ one
      chainGuardExpr.eval (· ∈ ·) (I.val ∘ v) ↔
        I.val s ∈ U ^ f α.val ∧ I.val F = range (I.val s) ∧
          ∀ x ∈ I.val F, ∀ y ∈ I.val F, Compatible U (f o) x y ∨ Compatible U (f o) y x := by
    letI := generic_extension_zf tQ K rQ inQ topQ
    let I := genericNameModel tQ K rQ
    have same : I.val ∘ v =
        ![I.val s,I.val F,quotientPoset tQ rQ K P π one,check tQ K rQ one o,check tQ K rQ one α.val] := by
      funext i
      fin_cases i <;> first | rfl | exact (quotientPoset_eq_value tQ rQ K P π one).symm
    dsimp only
    rw [same]
    exact chainGuard_eval _ _ _ _ _
  have here : chainGuardExpr.eval (· ∈ ·) (N.val ∘ v) := by
    apply (reads H).mpr
    change N.val s ∈ S ^ extα.val ∧ N.val F = range (N.val s) ∧ _
    rw [his,hF]
    refine ⟨typed,rfl,fun p hp q hq => ?_⟩
    letI := IsFunction.of_mem typed
    have pS := range_subset_of_mem_function typed p hp
    have qS := range_subset_of_mem_function typed q hq
    obtain ⟨i,ip⟩ := mem_range_iff.mp hp
    obtain ⟨k,kq⟩ := mem_range_iff.mp hq
    have ia := (mem_of_mem_functions typed ip).1
    have ka := (mem_of_mem_functions typed kq).1
    let io := (extα.ordinal.of_mem ia).toOrdinal
    let ko := (extα.ordinal.of_mem ka).toOrdinal
    have pEq : value chain i = p := value_of_entry ip
    have qEq : value chain k = q := value_of_entry kq
    rcases lt_trichotomy io ko with lt | eq | gt
    · have rel := descending k ka i (show i ∈ k from lt)
      rw [pEq,qEq] at rel
      exact .inr ((separative_reads qS pS).mp rel)
    · have same : i = k := congrArg Ordinal.val eq
      have pq : p = q := pEq.symm.trans ((congrArg (value chain) same).trans qEq)
      rw [← pq]
      have order := quotient_preorder tQ rQ H inQ topQ tr rf (π := π)
      exact .inl ((separative_reads pS pS).mp (separative_refl order.2 order.1 p pS))
    · have rel := descending i ia k (show k ∈ i from gt)
      rw [pEq,qEq] at rel
      exact .inl ((separative_reads pS qS).mp rel)
  obtain ⟨guard,hg,forces⟩ := (generic_below_truth tQ rQ H chainGuardExpr v).mp here
  refine ⟨s,F,guard,hg,his,fun K gK => ?_⟩
  letI := generic_extension_zf tQ K rQ inQ topQ
  let I := genericNameModel tQ K rQ
  let U := quotientPoset tQ rQ K P π one
  let f := checkEmbedding tQ K rQ inQ topQ
  obtain ⟨typedK,rangeEq,comp⟩ := (reads K).mp
    ((below_iff_every_generic tQ rQ (H.condition _ hg) chainGuardExpr v).mp forces K gK)
  have Usub : U ⊆ f.toEmbedding P := fun z hz => by
    obtain ⟨p,hp,_,rfl⟩ := (quotientPoset_reads tQ rQ K P π one z).mp hz
    exact (f.mem_iff _ _).mpr hp
  have project (p : V) (hit : f.toEmbedding p ∈ I.val F) : K.holds (value π p) := by
    obtain ⟨q,_,hq,eq⟩ := (quotientPoset_reads tQ rQ K P π one _).mp
      (range_subset_of_mem_function typedK _ (rangeEq ▸ hit))
    exact (f.toEmbedding.injective eq).symm ▸ hq
  refine ⟨mem_function_of_mem_function_of_subset typedK Usub,
    rangeEq,fun p _ => project p,fun p hp q hq sp sq => ?_⟩
  have up := range_subset_of_mem_function typedK _ (rangeEq ▸ sp)
  have uq := range_subset_of_mem_function typedK _ (rangeEq ▸ sq)
  rcases comp _ sp _ sq with pq | qp
  · exact Or.inl ((quotient_separative_iff tr rf tQ rQ K inQ topQ fn mono lift hp hq (project _ sp) (project _ sq)).mp
      ((separative_reads up uq).mpr pq))
  · exact Or.inr ((quotient_separative_iff tr rf tQ rQ K inQ topQ fn mono lift hq hp (project _ sq) (project _ sp)).mp
      ((separative_reads uq up).mpr qp))

end OpenTuring.SetTheory.Forcing
