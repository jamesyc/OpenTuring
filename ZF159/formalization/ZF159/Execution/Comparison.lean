module
public import ZF159.Machine.Program
public import OpenTuring.RegisterMachine.Blocks.Comparison

@[expose] public section
namespace ZF159
open OpenTuring.RegisterMachine.Blocks.Eight

def shiftTest : Comparison := ⟨0, 3, 1, 2, 4, 2274, 5, 6, 2279, 7, 8⟩
def firstGuard : Comparison := ⟨2168, 2171, 2169, 2170, 2172, 2275, 2173, 2174, 2280, 2175, 2178⟩
def secondGuard : Comparison := ⟨2180, 2183, 2181, 2182, 2184, 2276, 2185, 2186, 2231, 2187, 2238⟩
def implicationTest : Comparison := ⟨2231, 2234, 2232, 2233, 2235, 2277, 2236, 2237, 2259, 2238, 2264⟩

end ZF159
