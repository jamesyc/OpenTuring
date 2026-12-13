module

public import ZF171.Verification.SiteRange

@[expose] public section

namespace ZF171.Verification

verify_interval interval5_left 1600 1856 8 using siteCheck
verify_interval interval5_right 1856 1920 8 using siteCheck

theorem interval5 : OpenTuring.Verification.Interval siteCheck 1600 1920 :=
  interval5_left.join interval5_right

end ZF171.Verification
