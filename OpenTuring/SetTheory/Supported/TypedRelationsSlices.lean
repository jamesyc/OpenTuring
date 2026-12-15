module
public import OpenTuring.SetTheory.Supported.TypedRelationsComprehension

/-! Small interfaces for proper finite slices and typed environments used
by concrete relation constructors. All levels are elements of the host
model; the external length merely records a fixed formula's finite sorts. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Tower.TypedRelations
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.Membership
open OpenTuring.SetTheory.Order

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {order : DefinableGlobalWellOrder V} (ladder : ClosedLadder order) (top : Ordinal V)

structure ProperSlice {length : Nat} (levels : Fin (length + 2) → V) : Prop where
  bounded : ∀ i, levels i ∈ succ (top : V)
  proper : ∀ i, levels i ≠ 0
  increases : ∀ i : Fin (length + 1), levels i.castSucc ∈ levels i.succ

theorem ProperSlice.below {top : Ordinal V} {length : Nat} {levels : Fin (length + 2) → V}
    (slice : ProperSlice top levels) {i j : Fin (length + 2)} (next : NextSort i j) : levels i ∈ levels j := by
  let k : Fin (length + 1) := ⟨i.val,by have := j.isLt; unfold NextSort at next; omega⟩
  have first : k.castSucc = i := Fin.ext rfl
  have second : k.succ = j := Fin.ext next
  exact first ▸ second ▸ slice.increases k

def prefixLevels {length smaller : Nat} (levels : Fin (length + 2) → V)
    (bound : smaller ≤ length) : Fin (smaller + 2) → V :=
  fun i => levels (i.castLE (Nat.add_le_add_right bound 2))

omit [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
@[simp] theorem prefixLevels_self {length : Nat} (levels : Fin (length+2) → V) (bound : length ≤ length) :
    prefixLevels levels bound = levels := by
  funext i
  rfl

theorem ProperSlice.prefix {top : Ordinal V} {length smaller : Nat} {levels : Fin (length + 2) → V}
    (slice : ProperSlice top levels) (bound : smaller ≤ length) : ProperSlice top (prefixLevels levels bound) where
  bounded _ := slice.bounded _
  proper _ := slice.proper _
  increases i := slice.increases ⟨i.val,lt_of_lt_of_le i.isLt (Nat.add_le_add_right bound 1)⟩

def TypedEnvironment {height n : Nat} (levels : Fin height → V) (sorts : Fin n → Fin height)
    (env : Fin n → V) : Prop := ∀ i, env i ∈ value (types ladder top) (levels (sorts i))

theorem TypedEnvironment.cons {ladder : ClosedLadder order} {top : Ordinal V}
    {height n : Nat} {levels : Fin height → V} {sorts : Fin n → Fin height}
    {env : Fin n → V} (typed : TypedEnvironment ladder top levels sorts env)
    {sort : Fin height} {point : V} (inside : point ∈ value (types ladder top) (levels sort)) :
    TypedEnvironment ladder top levels (Fin.cases sort sorts) (point :> env) := by
  intro i
  cases i using Fin.cases with
  | zero => exact inside
  | succ i => exact typed i

theorem TypedEnvironment.empty {height : Nat} (levels : Fin height → V) :
    TypedEnvironment ladder top levels ![] ![] := by intro i; exact Fin.elim0 i

theorem singletonFormula_slice {length n : Nat} {sorts : Fin n → Fin (length + 2)}
    (point result : Fin n) (next : NextSort (sorts point) (sorts result))
    {levels : Fin (length + 2) → V} (slice : ProperSlice top levels)
    {env : Fin n → V} (typed : TypedEnvironment ladder top levels sorts env) :
    (singletonFormula point result next).Holds
      (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top) levels env ↔
        env result = singletonObject (levels (sorts point)) (env point) :=
  singletonFormula_iff ladder top point result next levels env (slice.bounded _) (slice.proper _)
    (slice.below next) (typed point) (typed result)

theorem orderedFormula_slice {length n : Nat} {sorts : Fin n → Fin (length + 2)}
    (first second result : Fin n) (middle : Fin (length + 2))
    (same : sorts first = sorts second)
    (firstNext : NextSort (sorts first) middle) (secondNext : NextSort middle (sorts result))
    {levels : Fin (length + 2) → V} (slice : ProperSlice top levels)
    {env : Fin n → V} (typed : TypedEnvironment ladder top levels sorts env) :
    (orderedFormula first second result middle same firstNext secondNext).Holds
      (pool ladder top) (types ladder top) (books ladder top) (decoders ladder top) levels env ↔
        env result = orderedObject ladder top (levels (sorts first)) (levels middle)
          (levels (sorts result)) (env first) (env second) :=
  orderedFormula_iff ladder top first second result middle same firstNext secondNext levels env
    (slice.bounded _) (slice.proper _) (slice.below firstNext) (slice.below secondNext)
    (typed first) (same ▸ typed second) (typed result)

end OpenTuring.SetTheory.Supported.Tower.TypedRelations
