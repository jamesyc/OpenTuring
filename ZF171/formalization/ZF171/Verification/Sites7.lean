module

public import ZF171.Verification.SiteRange

@[expose] public section

namespace ZF171.Verification

verify_interval interval7_left 2240 2496 8 using siteCheck
verify_interval interval7_right 2496 2624 8 using siteCheck

theorem interval7 : OpenTuring.Verification.Interval siteCheck 2240 2624 :=
  interval7_left.join interval7_right

verify_interval intervalTail 2624 2626 8 using siteCheck

end ZF171.Verification
