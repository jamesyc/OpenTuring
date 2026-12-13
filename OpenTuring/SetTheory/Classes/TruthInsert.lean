module
public import OpenTuring.SetTheory.Classes.WordInsert

@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation
namespace OpenTuring.SetTheory.Classes.WordInsert
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Recursion
open SequenceInsert

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem insertion_truth_defined (d cut value word oldTable newTable : V) :
    ℒₛₑₜ-predicate (fun i => i ∈ lh word → cut ⊆ nodeArity word i →
      ∀ args, Tuple d args (nodeArity word i) → ∀ longer,
        Inserts cut value args longer → (args ∈ znth oldTable i ↔ longer ∈ znth newTable i)) := by
  letI := nodeArity_defined (V := V)
  letI := tuple_defines (V := V) |>.to_definable
  letI := inserts_definable cut value
  definability

/-- The renaming theorem is proved by the model's own ordinal induction.
The input word and its arities may be nonstandard. -/
theorem inserted_evaluation {d cut value word translated oldTable newTable : V}
    (cutNat : cut ∈ (ω : V)) (valueIn : value ∈ d)
    (wf : IsFormulaWord word) (compiled : InsertsWord cut word translated)
    (old : EvaluationPrefix d word (lh word) oldTable)
    (new : EvaluationPrefix d translated (lh translated) newTable) :
    ∀ i ∈ lh word, cut ⊆ nodeArity word i → ∀ args, Tuple d args (nodeArity word i) → ∀ longer,
      Inserts cut value args longer → (args ∈ znth oldTable i ↔ longer ∈ znth newTable i) := by
  let P (i : V) := i ∈ lh word → cut ⊆ nodeArity word i →
    ∀ args, Tuple d args (nodeArity word i) → ∀ longer,
      Inserts cut value args longer → (args ∈ znth oldTable i ↔ longer ∈ znth newTable i)
  have defined : ℒₛₑₜ-predicate P := insertion_truth_defined d cut value word oldTable newTable
  have each : ∀ i : Ordinal V, P i := by
    apply transfinite_induction P defined
    intro i earlier inside bound args tuple longer expanded
    have atNew : i.val ∈ lh translated := compiled.length.symm ▸ inside
    have formation := wf.2.2 i.val inside
    have hasLonger := expanded.tuple cutNat formation.1 bound tuple valueIn
    rw [←(compiled.fields inside).1] at hasLonger
    rw [old.on_tuple wf inside tuple,new.on_tuple (compiled.wellFormed wf) atNew hasLonger]
    have prior (x : V) (before : x ∈ i.val) : P x := earlier (IsOrdinal.of_mem before).toOrdinal before
    have higher (x : V) (before : x ∈ i.val) : x ∈ lh word :=
      (isOrdinal_lh word).toIsTransitive.transitive i.val inside x before
    have reads (slot : V) (inRange : slot ∈ nodeArity word i.val) :
        znth longer (bump cut slot) = znth args slot := expanded.reads slot (tuple.2.1.symm ▸ inRange)
    have bodyTruth (body : V) (earlierBody : body ∈ i.val)
        (arityBody : nodeArity word body = succ (nodeArity word i.val)) (y : V) (yd : y ∈ d) :
        (args ⁀' y) ∈ znth oldTable body ↔ (longer ⁀' y) ∈ znth newTable body := by
      have argument := tuple.append yd
      rw [←arityBody] at argument
      have childBound : cut ⊆ nodeArity word body := by
        rw [arityBody]
        exact fun a ha => mem_succ_iff.mpr (.inr (bound a ha))
      have added := expanded.append cutNat (tuple.2.1.symm ▸ formation.1) tuple.1 (tuple.2.1.symm ▸ bound) y
      exact prior body earlierBody (higher _ earlierBody) childBound _ argument _ added
    rcases formation.2 with ⟨memory,left,right⟩|⟨equality,left,right⟩|falsehood|
      ⟨implication,left,right,leftArity,rightArity⟩|⟨existential,body,arityBody⟩|⟨bounded,body,boundSlot,arityBody⟩
    · obtain ⟨tag,lhs,rhs⟩ := compiled.atom inside memory (.inl rfl)
      rw [NodeSatisfies.atomic_mem memory,NodeSatisfies.atomic_mem tag,lhs,rhs,reads _ left,reads _ right]
    · obtain ⟨tag,lhs,rhs⟩ := compiled.atom inside equality (.inr rfl)
      rw [NodeSatisfies.atomic_eq equality,NodeSatisfies.atomic_eq tag,lhs,rhs,reads _ left,reads _ right]
    · rw [NodeSatisfies.falsity falsehood,NodeSatisfies.falsity (compiled.other inside falsehood (.inl rfl)).1]
    · obtain ⟨tag,lhs,rhs⟩ := compiled.other inside implication (.inr (.inl rfl))
      rw [NodeSatisfies.implication implication,NodeSatisfies.implication tag,lhs,rhs]
      exact (prior _ left (higher _ left) (leftArity.symm ▸ bound) _ (by rwa [leftArity]) _ expanded).imp
        (prior _ right (higher _ right) (rightArity.symm ▸ bound) _ (by rwa [rightArity]) _ expanded)
    · obtain ⟨tag,bodyIndex,_⟩ := compiled.other inside existential (.inr (.inr rfl))
      rw [NodeSatisfies.existential existential,NodeSatisfies.existential tag,bodyIndex]
      exact exists_congr fun y => and_congr_right fun yd => bodyTruth _ body arityBody y yd
    · obtain ⟨tag,bodyIndex,boundShift⟩ := compiled.bounded inside bounded
      rw [NodeSatisfies.boundedExistential bounded,NodeSatisfies.boundedExistential tag,bodyIndex,boundShift,reads _ boundSlot]
      exact exists_congr fun y => and_congr_right fun yd => and_congr_right fun _ => bodyTruth _ body arityBody y yd
  intro i inside
  letI := isOrdinal_lh word
  exact each (IsOrdinal.of_mem inside).toOrdinal inside

theorem inserted_satisfaction {d cut value word translated i args longer : V}
    (cutNat : cut ∈ (ω : V)) (valueIn : value ∈ d)
    (wf : IsFormulaWord word) (compiled : InsertsWord cut word translated) (inside : i ∈ lh word)
    (bound : cut ⊆ nodeArity word i) (tuple : Tuple d args (nodeArity word i))
    (expanded : Inserts cut value args longer) :
    Satisfies d word i args ↔ Satisfies d translated i longer := by
  obtain ⟨oldTable,old⟩ := evaluation_exists d wf
  obtain ⟨newTable,new⟩ := evaluation_exists d (compiled.wellFormed wf)
  rw [Satisfies.iff_mem wf old,Satisfies.iff_mem (compiled.wellFormed wf) new]
  exact inserted_evaluation cutNat valueIn wf compiled old new i inside bound args tuple longer expanded

end OpenTuring.SetTheory.Classes.WordInsert
