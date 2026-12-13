module
public import I3_276.Statement
public import OpenTuring.Logic.BinaryHistoryFormula

open OpenTuring.Logic.Membership
@[expose] public section

open I3_276.Shared

open OpenTuring

namespace I3_276

open OpenTuring.Logic.FirstOrder

namespace MachineFormula

open OpenTuring.Logic.Membership.UncheckedSetFormula
open OpenTuring.Machine.Packed (RowFormat)

def stepRow (s t : Levels) (q : Fin 276) (read : Bool) : UncheckedSetFormula :=
  let row := RowFormat.decode (literal[2 * q.val + (if read then 1 else 0)]?.getD 0)
  successfulRow q.val read row.write row.right row.next s t

def literalStep (s t : Levels) : UncheckedSetFormula :=
  anyOf ((List.finRange 276).map fun q => either (stepRow s t q false) (stepRow s t q true))

def halts : UncheckedSetFormula :=
  someSet fun n => someSet fun domain => someSet fun history => someSet fun origin =>
    someSet fun start => someSet fun finish =>
      allOf [natObject n, successor n domain, functionOn history domain, empty origin,
        configCode ⟨origin, origin, origin⟩ start, graphValue history origin start,
        graphValue history n finish,
        someConfig fun final => both (configCode final finish) (numeral 276 final.state),
        eachIn n fun i => someSet fun next => someConfig fun s => someConfig fun t =>
          someSet fun before => someSet fun after =>
            allOf [successor i next, graphValue history i before, graphValue history next after,
              configCode s before, configCode t after, literalStep s t]]

variable {V : Type} {E : V → V → Prop} {d : Nat} {env : Nat → V} {default : V}

theorem holds_literalStep {s t : Levels} (hs : inScope d s) (ht : inScope d t) :
    holds E (literalStep s t) d env default ↔
      Internal.LiteralStep E (levelValue env s) (levelValue env t) := by
  simp only [literalStep, holds_anyOf_map, List.mem_finRange, true_and, holds_either,
    stepRow, holds_successfulRow _ _ _ _ _ hs ht, Internal.LiteralStep, Bool.exists_bool,
    RowFormat.decode, ← Bool.beq_eq_decide_eq, and_or_left]

private theorem scope_literalStep {d : Nat} {s t : Levels} (hs : inScope d s) (ht : inScope d t) :
    Scoped d (literalStep s t) := by
  simp only [literalStep, scope_anyOf, List.forall_mem_map, scope_either, stepRow,
    scope_successfulRow _ _ _ _ _ hs ht, and_self, implies_true]

set_option maxHeartbeats 3000000 in
/-- The set formula interprets as an internal finite computation, even in
a model with nonstandard natural numbers. -/
theorem holds_halts : holds E halts d env default ↔ Internal.Halts E := by
  simp (disch := first | omega | (simp only [inScope, OpenTuring.Logic.FirstOrder.Internal.Configuration.state,
      OpenTuring.Logic.FirstOrder.Internal.Configuration.left, OpenTuring.Logic.FirstOrder.Internal.Configuration.right]; omega)) only
    [halts, someConfig, allOf, holds_someSet, holds_both, holds_natObject, holds_successor,
      holds_functionOn, holds_empty, holds_configCode, holds_graphValue, holds_numeral,
      holds_eachIn, holds_literalStep, holds_neg, holds_falsity, not_false_eq_true, and_true,
      levelValue, OpenTuring.Store.get_set, OpenTuring.Store.get_set_other, Internal.Halts]
  constructor
  · rintro ⟨n, domain, history, zero, start, finish, hn, hd, hf, hz, hs, hstart, hfinish,
      ⟨q, l, r, hcode, hq⟩, steps⟩
    refine ⟨n, domain, history, zero, start, finish, hn, hd, hf, hz, hs, hstart, hfinish,
      ⟨⟨q, l, r⟩, hcode, hq⟩, fun i hi => ?_⟩
    obtain ⟨next, q, l, r, q', l', r', b, a, rest⟩ := steps i hi
    exact ⟨next, ⟨q, l, r⟩, ⟨q', l', r'⟩, b, a, rest⟩
  · rintro ⟨n, domain, history, zero, start, finish, hn, hd, hf, hz, hs, hstart, hfinish,
      ⟨⟨q, l, r⟩, hcode, hq⟩, steps⟩
    refine ⟨n, domain, history, zero, start, finish, hn, hd, hf, hz, hs, hstart, hfinish,
      ⟨q, l, r, hcode, hq⟩, fun i hi => ?_⟩
    obtain ⟨next, ⟨q, l, r⟩, ⟨q', l', r'⟩, b, a, rest⟩ := steps i hi
    exact ⟨next, q, l, r, q', l', r', b, a, rest⟩

theorem scope_halts (d : Nat) : Scoped d halts := by
  simp (disch := first | omega | (simp only [inScope, OpenTuring.Logic.FirstOrder.Internal.Configuration.state,
      OpenTuring.Logic.FirstOrder.Internal.Configuration.left, OpenTuring.Logic.FirstOrder.Internal.Configuration.right]; omega)) only
    [halts, someConfig, allOf, scope_someSet, scope_both, scope_natObject, scope_successor,
      scope_functionOn, scope_empty, scope_configCode, scope_graphValue, scope_numeral,
      scope_eachIn, scope_literalStep, scope_neg, scope_falsity, and_self]

end MachineFormula

def haltingSentence : Formula := MachineFormula.halts 0

/-- The halting sentence represents the literal 276-state table in
every model of ZFC + I3. -/
theorem haltingSentence_represents : RepresentsHalting haltingSentence := by
  refine ⟨MachineFormula.scope_halts 0, ?_⟩
  intro V E _ _ env
  exact (eval_congr_bound haltingSentence (MachineFormula.scope_halts 0)
    (t := UncheckedSetFormula.assignment 0 env (env 0)) (fun i hi => by omega)).trans MachineFormula.holds_halts

end I3_276
