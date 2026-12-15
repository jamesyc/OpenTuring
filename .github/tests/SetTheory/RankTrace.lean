module
import OpenTuring.SetTheory.Rank.EvenOrdinal
import OpenTuring.SetTheory.Rank.StageTrace

set_option warningAsError true in
assert_not_imported OpenTuring.SetTheory.Rank.FoundationRankChoice OpenTuring.SetTheory.Coding.CodedElementarity
  OpenTuring.Theory.I0.ReverseRank OpenTuring.Theory.I0.Iteration.Rank.RankCriticalPoint

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank

variable {V : Type} [SetStructure V] [Nonempty V]

section
variable [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

-- A client supplies only an internal graph; no embedding or choice principle.
example (γ : Ordinal V) {g : V}
    (spec : ∀ x y : V, ⟨x, y⟩ₖ ∈ g ↔ x ∈ γ.val ∧ y = cumulativeLevel x) :
    StageTrace g γ.val (cumulativeLevel γ.val) :=
  StageTrace.of_graph γ spec

example (γ : Ordinal V) {g W : V} (trace : StageTrace g γ.val W) :
    ∀ i ∈ γ.val, ∀ a ∈ W, ⟨i, a⟩ₖ ∈ g → a = cumulativeLevel i :=
  StageTrace.correct γ trace

end

-- Parity does not need Replacement.
example [V↓[ℒₛₑₜ] ⊧* 𝗭] (γ : Ordinal V) (closed : ∀ α < γ, α.succ < γ) :
    evenOrdinalDef.Evalb ![γ.val] :=
  SuccClosed.even γ closed
