module
public import OpenTuring.SetTheory.Classes.EndEmbeddingWords
public import OpenTuring.SetTheory.Coding.SetSatisfaction

/-! Satisfaction of internally finite words on corresponding sets is absolute under end embeddings. -/
@[expose] public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Coding.FormulaWords
namespace OpenTuring.SetTheory.MembershipEndEmbedding

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {W : Type} [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (j : MembershipEndEmbedding V W)
local notation "f" => j.toEmbedding

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem bounded_exists {d : V} {R : W → Prop} {P : V → Prop}
    (read : ∀ v, R (f v) ↔ P v) : (∃ v ∈ f d, R v) ↔ ∃ v ∈ d, P v := by
  constructor
  · rintro ⟨u,hu,h⟩
    obtain ⟨v,hv,rfl⟩ := (j.mem_image_iff u d).mp hu
    exact ⟨v,hv,(read v).mp h⟩
  · rintro ⟨v,hv,h⟩
    exact ⟨f v,(j.mem_iff v d).mpr hv,(read v).mpr h⟩

theorem map_node_satisfies {d word i table args : V} (sw : Seq word) (st : Seq table) (sa : Seq args) :
    NodeSatisfies (f d) (f word) (f i) (f table) (f args) ↔ NodeSatisfies d word i table args := by
  have tag (k : Nat) : f (nodeKind word i) = SetTheory.ofNat k ↔ nodeKind word i = SetTheory.ofNat k := by
    rw [← j.map_numeral k,j.toEmbedding.injective.eq_iff]
  simp only [NodeSatisfies,← j.map_kind sw,← j.map_first sw,← j.map_second sw,← j.map_znth sa,
    ← j.map_znth st,tag,j.mem_iff,j.toEmbedding.injective.eq_iff]
  refine or_congr Iff.rfl (or_congr Iff.rfl (or_congr Iff.rfl (or_congr ?_ ?_)))
  · exact and_congr Iff.rfl (j.bounded_exists fun v => by rw [← j.map_cons args v sa,j.mem_iff])
  · exact and_congr Iff.rfl (j.bounded_exists fun v => by rw [← j.map_cons args v sa,j.mem_iff,j.mem_iff])

theorem map_evaluation {d word table : V} (sw : Seq word) (e : EvaluationPrefix d word (lh word) table) :
    EvaluationPrefix (f d) (f word) (lh (f word)) (f table) := by
  have len := j.map_length word sw
  refine ⟨j.map_seq _ e.sequence,(j.map_length _ e.sequence).symm.trans ((congrArg f e.length).trans len),?_⟩
  intro i hi z
  obtain ⟨k,hk,rfl⟩ := (j.mem_image_iff i (lh word)).mp (len.symm ▸ hi)
  have old (a : V) : f a ∈ znth (f table) (f k) ↔ f a ∈ tupleUniverse (f d) ∧
      lh (f a) = nodeArity (f word) (f k) ∧ NodeSatisfies (f d) (f word) (f k) (f table) (f a) := by
    rw [← j.map_znth e.sequence,j.mem_iff,← j.map_tuple_universe,j.mem_iff,e.evaluates k hk a]
    apply and_congr_right
    intro tuple
    have hs := ((mem_tupleUniverse d a).mp tuple).1
    rw [← j.map_length a hs,← j.map_arity sw,j.toEmbedding.injective.eq_iff,
      j.map_node_satisfies sw e.sequence hs]
  constructor
  · intro hz
    obtain ⟨a,_,rfl⟩ := (j.mem_image_iff z (znth table k)).mp ((j.map_znth e.sequence k).symm ▸ hz)
    exact (old a).mp hz
  · intro valid
    obtain ⟨a,_,rfl⟩ := (j.mem_image_iff z (tupleUniverse d)).mp ((j.map_tuple_universe d).symm ▸ valid.1)
    exact (old a).mpr valid

/-- Satisfaction on an old set agrees at every old formula and index,
including internally finite words of nonstandard length. -/
theorem map_satisfies {d word i args : V} (formed : IsFormulaWord word) :
    Satisfies (f d) (f word) (f i) (f args) ↔ Satisfies d word i args := by
  obtain ⟨table,e⟩ := evaluation_exists d formed
  rw [Satisfies.iff_mem ((j.map_word_iff formed.1).mpr formed) (j.map_evaluation formed.1 e),
    Satisfies.iff_mem formed e,← j.map_znth e.sequence,j.mem_iff]

end OpenTuring.SetTheory.MembershipEndEmbedding
