module
public import OpenTuring.Calculus.TaggedExpressions
public import I0_387.Source.ProofRules
public import I0_387.Source.NumberWord

@[expose] public section

/-! Bind the exact reordered AX calculus to the upstream generic Hilbert
calculus. The two EXTRA codes remain parameters until the final instance. -/
namespace I0_387Native.NativeRules
open OpenTuring.Calculus.SevenHead.Generic
open I0_387.Source

variable {X : Type}

def constructors (C : Codes X) : AX.Constructors X :=
  ⟨C.imp, C.mem, C.all, C.eq, C.bot⟩

end I0_387Native.NativeRules

namespace I0_387Native.NativeHilbert
open OpenTuring.Calculus.SevenHead.Generic I0_387.Source I0_387Native.NativeRules
variable {X : Type}
structure Rules (C : Codes X) where
  Prov : X → Prop
  implies {a b} : Prov a → Prov (C.imp a b) → Prov b
  generalize (label : X) {a} : Prov a → Prov (C.all label a)
  head {a b c x f} : f ∈ AX.heads (constructors C) a b c x → Prov f
  bundle {a b c} : c ≠ a → c ≠ b →
    Prov (AX.oldBundle (constructors C) (AX.factors (constructors C) a b c))
end I0_387Native.NativeHilbert

namespace I0_387Native.NativeRules
open OpenTuring.Calculus.SevenHead.Generic I0_387.Source
variable {X : Type}

def rules (C : Codes X) (truth choice rank : X) (order : Bool) : NativeHilbert.Rules C where
  Prov := Derives (constructors C) truth choice rank order
  implies := Derives.mp
  generalize label := Derives.gen label
  head {a b c x f} member := by
    apply Derives.head a b c x
    cases order with
    | false => exact member
    | true => exact (AX.reorder_perm (constructors C) a b c x).mem_iff.mpr member
  bundle {a b c} ca cb := by
    exact guard_convert (constructors C) truth choice rank (i := false) (j := order) a b c ca cb

/-- These codes occur only in specifications. Suppressing executable code
generation retains their expression trees instead of materializing numerals. -/
noncomputable def choiceCode : Nat := choice.code nativeOps
noncomputable def rankCode : Nat := revised.rank.code nativeOps

end I0_387Native.NativeRules
