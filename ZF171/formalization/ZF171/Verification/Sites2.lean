module

public import ZF171.Verification.SiteRange

@[expose] public section

namespace ZF171.Verification

verify_interval interval2_left 640 896 8 using siteCheck
verify_interval interval2_right 896 960 8 using siteCheck

theorem interval2 : OpenTuring.Verification.Interval siteCheck 640 960 :=
  interval2_left.join interval2_right

end ZF171.Verification
