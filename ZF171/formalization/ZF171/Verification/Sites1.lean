module

public import ZF171.Verification.SiteRange

@[expose] public section

namespace ZF171.Verification

verify_interval interval1_left 320 576 8 using siteCheck
verify_interval interval1_right 576 640 8 using siteCheck

theorem interval1 : OpenTuring.Verification.Interval siteCheck 320 640 :=
  interval1_left.join interval1_right

end ZF171.Verification
