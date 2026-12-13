module

public import ZF171.Verification.SiteRange

@[expose] public section

namespace ZF171.Verification

verify_interval interval4_left 1280 1536 8 using siteCheck
verify_interval interval4_right 1536 1600 8 using siteCheck

theorem interval4 : OpenTuring.Verification.Interval siteCheck 1280 1600 :=
  interval4_left.join interval4_right

end ZF171.Verification
