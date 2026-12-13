module
import OpenTuring.Arithmetic.PackedHalting

open OpenTuring.Arithmetic.Machine (haltsDef)
open OpenTuring.Arithmetic.Machine.InternalClock (PackedHistory history_iff_arithmetic)
open OpenTuring.Logic.FirstOrder.Expanded (GuardedArithmeticBase GuardedArithmeticModel OmegaDomain)
open OpenTuring.Machine.Packed (Machine)

variable {V : Type} {E G : V → V → Prop} {base : Prop} [GuardedArithmeticBase E base]
variable {model : GuardedArithmeticModel E G base} {inhabited : Nonempty V}

example (domain : OmegaDomain model inhabited) :
    PackedHistory (Machine.ofLiteral ⟨3⟩ 1 160) (E := E) ↔
      (haltsDef (Machine.ofLiteral ⟨3⟩ 1 160)).val.Evalb (![] : Fin 0 → domain.Points) :=
  history_iff_arithmetic (Machine.ofLiteral ⟨3⟩ 1 160) domain

example (domain : OmegaDomain model inhabited) :
    PackedHistory (Machine.ofLiteral ⟨12⟩ 1 81920) (E := E) ↔
      (haltsDef (Machine.ofLiteral ⟨12⟩ 1 81920)).val.Evalb (![] : Fin 0 → domain.Points) :=
  history_iff_arithmetic (Machine.ofLiteral ⟨12⟩ 1 81920) domain
