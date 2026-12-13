module

public import ZF171.Verification.SiteRange

@[expose] public section

namespace ZF171.Verification

verify_interval interval6_left 1920 2176 8 using siteCheck
verify_interval interval6_right 2176 2240 8 using siteCheck

theorem interval6 : OpenTuring.Verification.Interval siteCheck 1920 2240 :=
  interval6_left.join interval6_right

end ZF171.Verification
