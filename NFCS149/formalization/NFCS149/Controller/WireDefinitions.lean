module

public import NFCS149.Controller.WireData
public import NFCS149.Controller.Simulation
public import OpenTuring.RegisterMachine.Decoder.Supported

/-! Finite link and support conditions for the generated register controller.
Only route shapes are evaluated here; their segment replays are already
checked in the indexed segment table.
-/

@[expose] public section
namespace NFCS149.Controller.Certificate
open NFCS149.RegisterProgram
open OpenTuring.RegisterMachine

abbrev finish := Controller.finish program word

/-- Literal gate states and segment links for this controller. -/
def siteRoutes (pc : Label) : SupportedRoutes (Fin 8) Label where
  increment r := (word pc).1 == Arithmetic.incrementState r
  decrement r := (word pc).1 == Arithmetic.decrementState r
  success post next := checkRouteWith (fun _ => true) post
    25 0 (word pc).2 (finish next) (positiveRoute pc)
  zero post next := checkRouteWith (fun _ => true) post
    26 0 (word pc).2 (finish next) (zeroRoute pc)
  jump _ := false
  halt := true

def checkSite (pc : Label) : Bool :=
  (program pc).checkSupport mask pc && (siteRoutes pc).check (mask pc) (program pc)

theorem positive_segments_checked (pc : Label) :
    ∀ item ∈ positiveRoute pc, item.1.check = true := indexedRoute_checked _

theorem zero_segments_checked (pc : Label) :
    ∀ item ∈ zeroRoute pc, item.1.check = true := indexedRoute_checked _

end NFCS149.Controller.Certificate
