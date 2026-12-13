module
public import OpenTuring.Store
public import Mathlib.Data.List.OfFn

/-! Split a finite register file at a selected register. -/

@[expose] public section
namespace OpenTuring.RegisterMachine

def regPrefix {A : Type*} {R : Nat} (regs : Fin R → A) (k : Fin R) : List A :=
  (List.ofFn regs).take k.val

def regSuffix {A : Type*} {R : Nat} (regs : Fin R → A) (k : Fin R) : List A :=
  (List.ofFn regs).drop (k.val + 1)

theorem regPrefix_length {A : Type*} {R : Nat} (regs : Fin R → A) (k : Fin R) :
    (regPrefix regs k).length = k.val := by
  simp [regPrefix]

theorem ofFn_split {A : Type*} {R : Nat} (regs : Fin R → A) (k : Fin R) :
    List.ofFn regs = regPrefix regs k ++ regs k :: regSuffix regs k := by
  have fits : k.val < (List.ofFn regs).length := by simp
  have split := (List.take_append_drop k.val (List.ofFn regs)).symm
  rw [List.drop_eq_getElem_cons fits, List.getElem_ofFn] at split
  exact split

theorem ofFn_updateReg {A : Type*} {R : Nat} (regs : Fin R → A) (k : Fin R) (v : A) :
    List.ofFn (OpenTuring.Store.set regs k v) = regPrefix regs k ++ v :: regSuffix regs k := by
  have hset : List.ofFn (OpenTuring.Store.set regs k v) = (List.ofFn regs).set k.val v := by
    apply List.ext_getElem
    · simp
    intro i hi hj
    simp [List.getElem_set, OpenTuring.Store.set, Fin.ext_iff, eq_comm]
  rw [hset, List.set_eq_take_append_cons_drop, ite_eq_left (by simp)]
  rfl

end OpenTuring.RegisterMachine
