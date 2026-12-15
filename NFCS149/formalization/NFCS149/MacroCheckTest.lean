module
public import NFCS149.RegisterMacros
@[expose] public section
namespace NFCS149.RegisterMacros
set_option maxRecDepth 100000
set_option maxHeartbeats 0
example : PushAt 2011 (some 4) 2027 := by decide +kernel
example : StarAt 2027 2045 := by decide +kernel
end NFCS149.RegisterMacros
