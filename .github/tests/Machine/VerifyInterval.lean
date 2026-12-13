module
import OpenTuring.Verification.VerifyInterval

open OpenTuring.Verification

private def rowOk (n : Nat) : Bool := decide (n < 32)

verify_interval leftRows 0 12 3 using rowOk
verify_interval rightRows 12 32 3 using rowOk

private theorem rows : Interval rowOk 0 32 := join_intervals [leftRows, rightRows]

example : rowOk 31 = true := rows 31 (by decide) (by decide)
