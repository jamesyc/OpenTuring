module
import OpenTuring.FirstOrder.DirectTranslation

open FFL FFL.FirstOrder OpenTuring.FirstOrder

variable {L G : Language} [L.Eq] [G.Eq] {T : Theory L} [𝗘𝗤 _ ⪯ T]
variable {π : DirectTranslation T G} {M : Type} [Tarski.Structure L M]
variable (x : π.Model M)

/-- info: ↑x : M -/
#guard_msgs in
#check x.val

example : (x : M) = x.val := rfl
