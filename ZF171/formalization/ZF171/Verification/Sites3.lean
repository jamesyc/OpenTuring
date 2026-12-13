module

public import ZF171.Verification.SiteRange

@[expose] public section

namespace ZF171.Verification

verify_interval interval3_left 960 1216 8 using siteCheck
verify_interval interval3_right 1216 1280 8 using siteCheck

theorem interval3 : OpenTuring.Verification.Interval siteCheck 960 1280 :=
  interval3_left.join interval3_right

end ZF171.Verification
