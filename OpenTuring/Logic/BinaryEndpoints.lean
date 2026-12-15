module

public import OpenTuring.Logic.BinaryHaltingFormula
public import OpenTuring.Logic.BinaryEndpoints.Syntax
public import OpenTuring.Machine.Binary.TapeEncoding
public import OpenTuring.Machine.Binary.Zipper

open OpenTuring.Logic.Membership

/-! Reusable endpoints for closed binary history sentences. The configuration
records the tape relative to the head, as in the native tape semantics. -/

@[expose] public section

namespace OpenTuring.SetTheory.Arithmetic

open OpenTuring.Logic.FirstOrder
open OpenTuring.Machine.Binary OpenTuring.Machine.Binary.TapeEncoding

variable {Q : Type*} {V : Type u}

/-- The state and both tape stacks of a specified starting zipper. -/
def ZipperStart (E : V → V → Prop) (code : Q → Nat) (start : Zipper Q)
    (c : OpenTuring.Logic.FirstOrder.Internal.Configuration V) : Prop :=
  Numeral E (code start.state) c.state ∧
  Numeral E (packHalf start.project.tape.left) c.left ∧
  Numeral E (packHalf start.project.tape.right₀) c.right

/-- Observe a state irrespective of the tape or whether another step is defined. -/
def StateObservation (E : V → V → Prop) (code : Q → Nat) (state : Q)
    (c : OpenTuring.Logic.FirstOrder.Internal.Configuration V) : Prop :=
  Numeral E (code state) c.state

end OpenTuring.SetTheory.Arithmetic

namespace OpenTuring.Logic.Membership.UncheckedSetFormula

open OpenTuring.Machine.Binary OpenTuring.Machine.Binary.TapeEncoding
open OpenTuring.SetTheory.Arithmetic

variable {Q : Type*}

/-- The low bit on the right is the scanned cell. The low bit on the left
is its immediate neighbor. Absolute position is not encoded. -/
def zipperStartWith (emit : Nat → Nat → UncheckedSetFormula)
    (code : Q → Nat) (start : Zipper Q) (c : Levels) : UncheckedSetFormula :=
  both (emit (code start.state) c.state)
    (both (emit (packHalf start.project.tape.left) c.left)
      (emit (packHalf start.project.tape.right₀) c.right))

/-- Compile the state and both half tapes with compact numerals. -/
def zipperStart (code : Q → Nat) (start : Zipper Q) (c : Levels) : UncheckedSetFormula :=
  zipperStartWith compactNumeral code start c

def observeState (code : Q → Nat) (state : Q) (c : Levels) : UncheckedSetFormula :=
  compactNumeral (code state) c.state

theorem scope_zipperStartWith {emit : Nat → Nat → UncheckedSetFormula}
    (scope : ∀ n {d a}, a < d → Scoped d (emit n a))
    (code : Q → Nat) (start : Zipper Q) {d : Nat} {c : Levels}
    (hc : inScope d c) : Scoped d (zipperStartWith emit code start c) :=
  (scope_both _ _ _).mpr ⟨scope _ hc.1,
    (scope_both _ _ _).mpr ⟨scope _ hc.2.1, scope _ hc.2.2⟩⟩

theorem scope_zipperStart (code : Q → Nat) (start : Zipper Q) {d : Nat} {c : Levels}
    (hc : inScope d c) : Scoped d (zipperStart code start c) :=
  scope_zipperStartWith (emit := compactNumeral) (fun n {_ _} h => scope_compactNumeral n h) code start hc

theorem scope_observeState (code : Q → Nat) (state : Q) {d : Nat} {c : Levels}
    (hc : inScope d c) : Scoped d (observeState code state c) :=
  scope_compactNumeral _ hc.1

theorem holds_zipperStart (code : Q → Nat) (start : Zipper Q)
    {V : Type u} {E : V → V → Prop} {d : Nat} {c : Levels} {env : Nat → V} {default : V}
    (hc : inScope d c) :
    holds E (zipperStart code start c) d env default ↔ ZipperStart E code start (levelValue env c) := by
  obtain ⟨hq, hl, hr⟩ := hc
  simp only [zipperStart, zipperStartWith, holds_both, holds_compactNumeral _ hq,
    holds_compactNumeral _ hl, holds_compactNumeral _ hr, ZipperStart, levelValue]

theorem holds_observeState (code : Q → Nat) (state : Q)
    {V : Type u} {E : V → V → Prop} {d : Nat} {c : Levels} {env : Nat → V} {default : V}
    (hc : inScope d c) :
    holds E (observeState code state c) d env default ↔ StateObservation E code state (levelValue env c) :=
  holds_compactNumeral _ hc.1

/-- A closed-history template using a finite input and a caller-supplied endpoint. -/
def binaryObservation (encoding : StateEncoding Q) (table : Transition Q) (start : Zipper Q)
    (terminal : Levels → UncheckedSetFormula) : Formula :=
  binaryHistoryCompact encoding.states encoding.code table (fun _ => zipperStart encoding.code start) terminal 0

theorem binaryObservation_closed (encoding : StateEncoding Q) (table : Transition Q) (start : Zipper Q)
    (terminal : Levels → UncheckedSetFormula) (scope : ∀ {d c}, inScope d c → Scoped d (terminal c)) :
    Closed (binaryObservation encoding table start terminal) :=
  binaryHistoryCompact_closed encoding.states encoding.code table _ terminal
    (fun _ hc => scope_zipperStart encoding.code start hc) scope

theorem eval_binaryObservation (encoding : StateEncoding Q) (table : Transition Q) (start : Zipper Q)
    (terminal : Levels → UncheckedSetFormula) (scope : ∀ {d c}, inScope d c → Scoped d (terminal c))
    {V : Type u} (E : V → V → Prop) (valuation : Nat → V)
    (stops : OpenTuring.Logic.FirstOrder.Internal.Configuration V → Prop)
    (semantics : ∀ {d c env default}, inScope d c →
      (holds E (terminal c) d env default ↔ stops (levelValue env c))) :
    eval E (binaryObservation encoding table start terminal) valuation ↔
      HaltingHistory E (BinaryStep E encoding.code table) (fun _ => ZipperStart E encoding.code start) stops :=
  eval_binaryHistoryCompact encoding.states encoding.code table encoding.covers _ terminal
    (fun _ hc => scope_zipperStart encoding.code start hc) scope E valuation _ stops
    (fun _ hc => holds_zipperStart encoding.code start hc) semantics

/-- Reproduce the previous flat rows and unary finite input. To reconstruct
an old observation, also supply its original terminal (using `numeral`). -/
def binaryObservationUnary (encoding : StateEncoding Q) (table : Transition Q) (start : Zipper Q)
    (terminal : Levels → UncheckedSetFormula) : Formula :=
  binaryHistory encoding.states encoding.code table
    (fun _ => zipperStartWith numeral encoding.code start) terminal 0

theorem binaryObservationUnary_closed (encoding : StateEncoding Q) (table : Transition Q)
    (start : Zipper Q) (terminal : Levels → UncheckedSetFormula)
    (scope : ∀ {d c}, inScope d c → Scoped d (terminal c)) :
    Closed (binaryObservationUnary encoding table start terminal) :=
  binaryHistory_closed encoding.states encoding.code table _ terminal
    (fun _ hc => scope_zipperStartWith scope_numeral _ _ hc) scope

end OpenTuring.Logic.Membership.UncheckedSetFormula

namespace OpenTuring.Logic.Membership
open OpenTuring.Machine.Binary (Transition Zipper StateEncoding)
open OpenTuring.Logic.FirstOrder.Internal

namespace Observation
open UncheckedSetFormula

/-- Only the semantics of the endpoint must be supplied by a client. -/
def Reads {V : Type u} (test : Observation) (E : V → V → Prop)
    (observed : Configuration V → Prop) : Prop :=
  ∀ ⦃d c env default⦄, (h : inScope d c) →
    (eval E (test (Coordinates.ofLevels c h)).formula (assignment d env default) ↔ observed (levelValue env c))

open OpenTuring.SetTheory.Arithmetic
variable {V : Type u} {E : V → V → Prop}

theorem reads_atState {Q : Type*} (labels : StateEncoding Q) (q : Q) :
    Reads (atState labels q) E (StateObservation E labels.code q) :=
  fun ⦃_ _ _ _⦄ h => holds_observeState labels.code q h

theorem reads_left (n : Nat) :
    Reads (fun c => ScopedFormula.numeral n c.left) E (fun c => Numeral E n c.left) :=
  fun ⦃_ _ _ _⦄ h => holds_compactNumeral _ h.2.1

theorem reads_right (n : Nat) :
    Reads (fun c => ScopedFormula.numeral n c.right) E (fun c => Numeral E n c.right) :=
  fun ⦃_ _ _ _⦄ h => holds_compactNumeral _ h.2.2

theorem Reads.both {p q : Observation} {P Q : Configuration V → Prop}
    (left : Reads p E P) (right : Reads q E Q) :
    Reads (fun c => (p c).both (q c)) E (fun c => P c ∧ Q c) :=
  fun ⦃_ _ _ _⦄ h => and_congr (left h) (right h)

theorem reads_atConfiguration {Q : Type*} (labels : StateEncoding Q) (q : Q) (left right : Nat) :
    Reads (atConfiguration labels q left right) E
      (fun c => StateObservation E labels.code q c ∧ Numeral E left c.left ∧ Numeral E right c.right) :=
  (reads_atState labels q).both ((reads_left left).both (reads_right right))

theorem holds_erase {V : Type u} {test : Observation} {E : V → V → Prop}
    {observed : Configuration V → Prop} (reads : Reads test E observed)
    {d c env default} (h : inScope d c) :
    holds E (erase test c) d env default ↔ observed (levelValue env c) := by
  unfold holds erase
  unfold inScope at h
  rw [dite_eq_left h]
  exact reads h

end Observation

open UncheckedSetFormula OpenTuring.SetTheory.Arithmetic

def binaryObservationSentenceWith {Q : Type*} (edge : HistoryEdge) (labels : StateEncoding Q)
    (start : Zipper Q) (test : Observation) : Sentence :=
  ScopedFormula.history edge (fun _ c =>
    ⟨zipperStart labels.code start c.raw _, scope_zipperStart _ _ c.scope⟩) test

def binaryObservationSentence {Q : Type*} (labels : StateEncoding Q) (table : Transition Q)
    (start : Zipper Q) (test : Observation) : Sentence :=
  binaryObservationSentenceWith (HistoryEdge.flat labels table) labels start test

theorem binaryObservationSentence_formula {Q : Type*} (labels : StateEncoding Q)
    (table : Transition Q) (start : Zipper Q) (test : Observation) :
    (binaryObservationSentence labels table start test).formula =
      binaryObservation labels table start (Observation.erase test) := rfl

theorem eval_binaryObservationWith {Q : Type*} {V : Type u} {edge : HistoryEdge}
    {labels : StateEncoding Q} {table : Transition Q} {E : V → V → Prop}
    (steps : HistoryEdge.Reads edge labels table E) (start : Zipper Q)
    {test : Observation} {stops : Configuration V → Prop} (reads : Observation.Reads test E stops)
    (valuation : Nat → V) :
    eval E (binaryObservationSentenceWith edge labels start test).formula valuation ↔
      HaltingHistory E (BinaryStep E labels.code table) (fun _ => ZipperStart E labels.code start) stops :=
  eval_binaryHistoryWith _ (HistoryEdge.scope edge) (fun _ => zipperStart labels.code start)
    (Observation.erase test) (fun _ hc => scope_zipperStart _ _ hc) (Observation.scope test)
    E valuation _ (HistoryEdge.holds_erase steps) _ stops (fun _ hc => holds_zipperStart _ _ hc)
    (Observation.holds_erase reads)

/-- The compact and previous compilers agree in every structure when
their (possibly different) terminal tests read the same observation. -/
theorem eval_binaryObservation_iff_unary {Q : Type*} {V : Type u} (labels : StateEncoding Q)
    (table : Transition Q) (start : Zipper Q) {test old : Observation}
    {E : V → V → Prop} {stops : Configuration V → Prop}
    (reads : Observation.Reads test E stops) (previous : Observation.Reads old E stops)
    (valuation : Nat → V) :
    eval E (binaryObservationSentence labels table start test).formula valuation ↔
      eval E (binaryObservationUnary labels table start (Observation.erase old)) valuation := by
  refine (eval_binaryObservationWith (HistoryEdge.reads_flat labels table) start reads valuation).trans ?_
  symm
  refine eval_binaryHistory labels.states labels.code table labels.covers _ (Observation.erase old)
    (fun _ hc => scope_zipperStartWith scope_numeral _ _ hc) (Observation.scope old)
    E valuation _ stops ?_ (Observation.holds_erase previous)
  rintro _ _ _ _ _ _ ⟨hq, hl, hr⟩
  simp only [zipperStartWith, holds_both, holds_numeral _ hq, holds_numeral _ hl,
    holds_numeral _ hr, ZipperStart, levelValue]

theorem binaryObservationSentenceWith_congr {Q : Type*} {V : Type u} {first second : HistoryEdge}
    {labels : StateEncoding Q} {table : Transition Q} {E : V → V → Prop}
    (left : HistoryEdge.Reads first labels table E) (right : HistoryEdge.Reads second labels table E)
    (start : Zipper Q) {test : Observation} {stops : Configuration V → Prop}
    (reads : Observation.Reads test E stops) (valuation : Nat → V) :
    eval E (binaryObservationSentenceWith first labels start test).formula valuation ↔
      eval E (binaryObservationSentenceWith second labels start test).formula valuation :=
  (eval_binaryObservationWith left start reads valuation).trans
    (eval_binaryObservationWith right start reads valuation).symm

end OpenTuring.Logic.Membership
