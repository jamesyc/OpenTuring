module
import all Init.Data.Array.Basic
import all Init.Data.Array.Set
import all Init.Data.Nat.Control
import all Init.Data.Char.Basic
import all Init.Prelude
public import I0_387.Comparison.Rows
public import OpenTuring.Verification.VerifyInterval

public section
namespace I0_387.Comparison

set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option Elab.async false

verify_interval first 0 4096 8 using ok
verify_interval second 4096 8192 8 using ok
verify_interval third 8192 12288 8 using ok
verify_interval fourth 12288 15103 8 using ok

theorem allRows : OpenTuring.Verification.Interval ok 0 sourceCount :=
  .join (.join first second) (.join third fourth)

end I0_387.Comparison
