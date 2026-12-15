module

public import NF130.Postfix

/-! Literal macro locations generated from the authorized postfix rows.
Each code theorem checks actual RegisterProgram instructions in Lean. -/
@[expose] public section
namespace NF130.PostfixData
open NF130.Postfix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def entry : Calculus.Row → Nat
  | .extensional => 30000
  | .congruence => 30588
  | .konst => 30775
  | .tester => 30918
  | .composition => 31135
  | .transitivity => 31415

def finish : Calculus.Row → Nat
  | .extensional => 30588
  | .congruence => 30775
  | .konst => 30918
  | .tester => 31135
  | .composition => 31415
  | .transitivity => 3000

def script : Calculus.Row → Script
  | .extensional => [(.zero, 30011), (.cache, 30027), (.parameter, 30043), (.cache, 30059), (.apply, 30077), (.parameter, 30093), (.cache, 30109), (.apply, 30127), (.apply, 30145), (.successor, 30146), (.apply, 30164), (.apply, 30182), (.successor, 30183), (.parameter, 30199), (.parameter, 30215), (.cache, 30231), (.apply, 30249), (.parameter, 30265), (.cache, 30281), (.apply, 30299), (.apply, 30317), (.successor, 30318), (.apply, 30336), (.apply, 30354), (.rank, 30370), (.parameter, 30386), (.apply, 30404), (.apply, 30422), (.zero, 30433), (.cache, 30449), (.apply, 30467), (.successor, 30468), (.parameter, 30484), (.apply, 30502), (.rank, 30518), (.cache, 30534), (.apply, 30552), (.apply, 30570), (.apply, 30588)]
  | .congruence => [(.rank, 30604), (.parameter, 30620), (.apply, 30638), (.rank, 30654), (.cache, 30670), (.apply, 30688), (.parameter, 30704), (.cache, 30720), (.apply, 30738), (.apply, 30756), (.apply, 30774), (.successor, 30775)]
  | .konst => [(.zero, 30786), (.zero, 30797), (.cache, 30813), (.apply, 30831), (.successor, 30832), (.apply, 30850), (.rank, 30866), (.apply, 30884), (.cache, 30900), (.apply, 30918)]
  | .tester => [(.parameter, 30934), (.cache, 30950), (.apply, 30968), (.zero, 30979), (.cache, 30995), (.apply, 31013), (.successor, 31014), (.parameter, 31030), (.apply, 31048), (.rank, 31064), (.apply, 31082), (.rank, 31098), (.apply, 31116), (.apply, 31134), (.successor, 31135)]
  | .composition => [(.zero, 31146), (.successor, 31147), (.parameter, 31163), (.apply, 31181), (.rank, 31197), (.apply, 31215), (.cache, 31231), (.apply, 31249), (.parameter, 31265), (.zero, 31276), (.cache, 31292), (.apply, 31310), (.successor, 31311), (.apply, 31329), (.rank, 31345), (.cache, 31361), (.apply, 31379), (.apply, 31397), (.apply, 31415)]
  | .transitivity => [(.rank, 31431), (.parameter, 31447), (.apply, 31465), (.rank, 31481), (.cache, 31497), (.apply, 31515), (.parameter, 31531), (.cache, 31547), (.apply, 31565), (.apply, 31583), (.successor, 31584), (.apply, 31602), (.successor, 3000)]

theorem code_checked (row : Calculus.Row) :
    Script.Code (script row) (entry row) (finish row) := by
  cases row <;> decide +kernel

theorem letters_checked (row : Calculus.Row) :
    Calculus.letters? row = some ((script row).map (fun item => item.1.letter)) := by
  cases row <;> decide +kernel

end NF130.PostfixData
