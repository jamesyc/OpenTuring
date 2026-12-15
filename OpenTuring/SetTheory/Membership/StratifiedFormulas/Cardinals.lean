module
public import OpenTuring.SetTheory.Membership.StratifiedFormulas.Closure
public import OpenTuring.SetTheory.Membership.StratifiedFormulas.Graphs
public import OpenTuring.SetTheory.Cantorian.Basic
public import OpenTuring.SetTheory.Membership.PowerSet

/-! Typed formulas for singleton images and powersets. These definitions
are independent of extensionality and of a Cantorian-set axiom. -/
@[expose] public section
namespace OpenTuring.Theory.NF
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.Cantorian
variable {V : Type u} {E : V → V → Prop}

namespace Definable

theorem singletonImage {n : Nat} {types : Fin n → Int} [Nonempty V]
    (source image : Fin n) (next : types image = types source + 1) :
    Definable E types (fun args => SingletonImage E (args source) (args image)) := by
  let t := types source
  let inner : Fin (n+2) → Int := Fin.cases (t-1) (Fin.cases t types)
  have member : Definable E inner (fun args => E (args 0) (args source.succ.succ)) :=
    mem 0 source.succ.succ (by change t-1+1=t; omega)
  have single : Definable E inner (fun args => Pair E (args 0) (args 0) (args (0 : Fin (n+1)).succ)) :=
    pair 0 0 (0 : Fin (n+1)).succ rfl (by change t=t-1+1; omega)
  have right := (member.and single).ex_first
  have left : Definable E (Fin.cases t types) (fun args => E (args 0) (args image.succ)) :=
    mem 0 image.succ (by change types source+1=types image; omega)
  exact (left.iff right).all_first

theorem powerSet {n : Nat} {types : Fin n → Int} [Nonempty V]
    (source power : Fin n) (next : types power = types source + 1) :
    Definable E types (fun args => PowerSet E (args source) (args power)) := by
  have member : Definable E (Fin.cases (types source) types)
      (fun args => E (args 0) (args power.succ)) := mem 0 power.succ (by simpa using next.symm)
  have subset : Definable E (Fin.cases (types source) types)
      (fun args => Subset E (args 0) (args source.succ)) := subset 0 source.succ rfl
  exact (member.iff subset).all_first

end Definable

end OpenTuring.Theory.NF
