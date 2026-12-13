module

public import ZF171.Verification.SiteRange

@[expose] public section

namespace ZF171.Verification

verify_interval interval0_left 0 256 8 using siteCheck
verify_interval interval0_right 256 320 8 using siteCheck

theorem interval0 : OpenTuring.Verification.Interval siteCheck 0 320 :=
  interval0_left.join interval0_right

end ZF171.Verification
