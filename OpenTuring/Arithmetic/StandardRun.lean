module
public import OpenTuring.Arithmetic.Numerals
public import OpenTuring.Machine.Step

/-! Relate the packed machine's native runs to its arithmetic clock over `Nat`.
The corresponding clock inside a model is defined in `OpenTuring.Arithmetic.Clock`. -/

@[expose] public section

namespace OpenTuring.Arithmetic.Machine

open OpenTuring.Machine.Packed

variable {format : OpenTuring.Machine.Packed.RowFormat}

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

def totalStep (m : Machine format) (c : Configuration) : Configuration := (OpenTuring.Machine.Packed.step m c).getD c

def totalRun (m : Machine format) : Nat → Configuration → Configuration
  | 0, c => c
  | n+1, c => totalRun m n (totalStep m c)

theorem totalRun_last (m : Machine format) (n : Nat) (c : Configuration) :
    totalRun m (n+1) c = totalStep m (totalRun m n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih (totalStep m c)

noncomputable def encodeLiteral (c : Configuration) : Nat := encode c.state c.left c.right

@[simp] theorem encodeLiteral_blank : encodeLiteral blank = 0 := by
  simp [encodeLiteral,blank,encode,Arithmetic.pair]

theorem ofNat_nat (n : Nat) [n.AtLeastTwo] :
    @OfNat.ofNat Nat n (@instOfNatAtLeastTwo Nat n (Arithmetic.natCast Nat) _) = n :=
  Arithmetic.natCast_nat n

theorem tick_nat (m : Machine format) (c : Configuration) :
    tick m (encodeLiteral c) = encodeLiteral (totalStep m c) := by
  obtain ⟨q,l,r⟩ := c
  have row : digit m.table q r = m.table.lookup (2 * q + r % 2) := digit_nat_as_row m q r
  let d := m.table.lookup (2 * q + r % 2)
  have decoded : tick m (encodeLiteral ⟨q,l,r⟩) =
      if q < m.workingStates then
        if Nat.mod d 2 = 1 then encode (Nat.div d 4) (2*l+Nat.mod (Nat.div d 2) 2) (Nat.div r 2)
        else encode (Nat.div d 4) (Nat.div l 2)
          (4*Nat.div r 2 + 2*Nat.mod (Nat.div d 2) 2 + Nat.mod l 2)
      else encode q l r := by
    simp only [tick,encodeLiteral,encode,Arithmetic.pi₁_pair,Arithmetic.pi₂_pair,row,Arithmetic.natCast_nat,
      ofNat_nat,remIn_nat,divIn_nat,d]
  by_cases work : q < m.workingStates
  · rw [decoded,ite_eq_left work,totalStep,step_from_row m q l r work]
    simp only [Option.getD_some]
    by_cases direction : Nat.mod d 2 = 1 <;> simp only [d, direction, ↓reduceIte,encodeLiteral]
  · have stop := (step_none_iff m ⟨q,l,r⟩).mpr (Nat.le_of_not_gt work)
    rw [decoded,ite_eq_right work,totalStep,stop,Option.getD_none]
    rfl

private theorem iterate_totalStep (m : Machine format) (n : Nat) (c : Configuration) :
    ((totalStep m)^[n]) c = totalRun m n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, totalRun, ih]

private noncomputable def nativeCoding (m : Machine format) (start : Configuration) :
    OpenTuring.Arithmetic.CodedTransition.NativeCoding
      (haltingReading (M := Nat) m (encodeLiteral start)) Configuration where
  encode := encodeLiteral
  next := totalStep m
  initial := (· = start)
  observe := fun c => OpenTuring.Machine.Packed.step m c = none
  starts_iff code := by
    simp [haltingReading, Arithmetic.natCast_nat, eq_comm]
  step_eq := tick_nat m
  observe_iff c := by
    simp [haltingReading, encodeLiteral, encode, Arithmetic.natCast_nat, step_none_iff]

theorem clock_nat (m : Machine format) (n : Nat) (c : Configuration) :
    clock m n (encodeLiteral c) = encodeLiteral (totalRun m n c) := by
  have runEq := (nativeCoding m c).atTime_eq c n
  change (haltingReading (M := Nat) m (encodeLiteral c)).atTime n (encodeLiteral c) =
    encodeLiteral (((totalStep m)^[n]) c) at runEq
  rw [iterate_totalStep] at runEq
  exact runEq

theorem totalRun_of_run (m : Machine format) {n : Nat} {start stop : Configuration}
    (runTo : OpenTuring.PartialRun.advance (OpenTuring.Machine.Packed.step m) start n = some stop) : totalRun m n start = stop := by
  induction n generalizing start with
  | zero => exact Option.some.inj runTo
  | succ n ih =>
    cases first : OpenTuring.Machine.Packed.step m start with
    | none => simp [OpenTuring.PartialRun.advance,first] at runTo
    | some next =>
      simpa only [totalRun,totalStep,first,Option.getD_some] using
        ih (by simpa only [OpenTuring.PartialRun.advance,first,Option.bind_some] using runTo)

theorem halts_iff_totalRun (m : Machine format) (start : Configuration) :
    OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step m) start ↔ ∃ n, OpenTuring.Machine.Packed.step m (totalRun m n start) = none := by
  constructor
  · rintro ⟨n,finish,h,stop⟩
    exact ⟨n,(totalRun_of_run m h).symm ▸ stop⟩
  · rintro ⟨n,h⟩
    induction n generalizing start with
    | zero => exact ⟨0,start,rfl,h⟩
    | succ n ih =>
      cases first : OpenTuring.Machine.Packed.step m start with
      | none => exact ⟨0,start,rfl,first⟩
      | some next =>
        obtain ⟨m,finish,running,stop⟩ := ih next (by simpa [totalRun,totalStep,first] using h)
        exact ⟨m+1,finish,by simpa only [OpenTuring.PartialRun.advance,first,Option.bind_some] using running,stop⟩

theorem haltsFromDef_nat (m : Machine format) (start : Configuration) :
    (haltsFromDef m (encodeLiteral start)).val.Evalb (![] : Fin 0 → Nat) ↔ OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step m) start := by
  rw [haltsFromDef, (nativeCoding m start).reaches_iff, halts_iff_totalRun]
  change (∃ c n, c = start ∧ OpenTuring.Machine.Packed.step m ((totalStep m)^[n] c) = none) ↔ _
  simp [iterate_totalStep]

theorem eval_blankHalting_iff_halts (m : Machine format) :
    (haltsDef m).val.Evalb (![] : Fin 0 → Nat) ↔ OpenTuring.PartialRun.Halts (OpenTuring.Machine.Packed.step m) blank := by
  simpa [haltsDef] using haltsFromDef_nat m blank


end OpenTuring.Arithmetic.Machine
