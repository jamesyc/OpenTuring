module
import OpenTuring.Store.Placement

-- Extra physical locations retain their caller-provided frame.
def optionalPlacement {Role : Type u} : OpenTuring.Store.Placement Role (Option Role) where
  encode := some
  decode := id
  decode_encode _ := rfl
  encode_decode same := same.symm

example {Role : Type u} (values : Role → Type v) (frame : Option Role → Type v) :
    optionalPlacement.assemble values frame none = frame none := rfl

example {Role : Type u} [DecidableEq Role] (values : Role → Type v)
    (frame : Option Role → Type v) (next : Type v) :
    OpenTuring.Store.set (optionalPlacement.assemble values frame) none next =
      optionalPlacement.assemble values (OpenTuring.Store.set frame none next) :=
  optionalPlacement.assemble_set_unassigned values frame rfl next
