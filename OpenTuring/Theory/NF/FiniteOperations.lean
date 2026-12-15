module
public import OpenTuring.Theory.NF.Definability
public import OpenTuring.Theory.NF.Operations
public import OpenTuring.SetTheory.Membership.FiniteOperations

/-! Stratified formulas for finite set updates. -/
@[expose] public section

namespace OpenTuring.Theory.NF.Definable
open OpenTuring.SetTheory.Membership

variable {V : Type u} {E : V → V → Prop}

theorem adjoin {n : Nat} {types : Fin n → Int} [Nonempty V]
    (a x result : Fin n) (memberType : types a = types x + 1)
    (resultType : types result = types a) :
    Definable E types (fun args => Adjoin E (args a) (args x) (args result)) := by
  have left : Definable E (Fin.cases (types x) types)
      (fun args => E (args 0) (args result.succ)) :=
    mem 0 result.succ (by simp [resultType, memberType])
  have member : Definable E (Fin.cases (types x) types)
      (fun args => E (args 0) (args a.succ)) :=
    mem 0 a.succ (by simp [memberType])
  have equal : Definable E (Fin.cases (types x) types)
      (fun args => args 0 = args x.succ) := eq 0 x.succ rfl
  exact (all (types x) (left.iff (member.or equal))).congr (fun _ => Iff.rfl)

theorem remove {n : Nat} {types : Fin n → Int} [Nonempty V]
    (a x result : Fin n) (memberType : types a = types x + 1)
    (resultType : types result = types a) :
    Definable E types (fun args => Remove E (args a) (args x) (args result)) := by
  have left : Definable E (Fin.cases (types x) types)
      (fun args => E (args 0) (args result.succ)) :=
    mem 0 result.succ (by simp [resultType, memberType])
  have member : Definable E (Fin.cases (types x) types)
      (fun args => E (args 0) (args a.succ)) :=
    mem 0 a.succ (by simp [memberType])
  have equal : Definable E (Fin.cases (types x) types)
      (fun args => args 0 = args x.succ) := eq 0 x.succ rfl
  exact (all (types x) (left.iff (member.and equal.not))).congr (fun _ => Iff.rfl)

theorem adjoin_parameter {n : Nat} {types : Fin n → Int} [Nonempty V]
    (a result : Fin n) (same : types result = types a) (x : V) :
    Definable E types (fun args => Adjoin E (args a) x (args result)) := by
  have h : Definable E (Fin.cases (types a - 1) types)
      (fun args => Adjoin E (args a.succ) (args 0) (args result.succ)) :=
    adjoin a.succ 0 result.succ (by simp) (by simpa using same)
  exact (h.instantiate (types a - 1) x).congr (fun _ => Iff.rfl)


end OpenTuring.Theory.NF.Definable
