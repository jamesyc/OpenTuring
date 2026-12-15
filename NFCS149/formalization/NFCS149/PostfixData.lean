module

public import NFCS149.Postfix

/-! Literal macro locations generated from the authorized postfix rows.
Each code theorem checks actual RegisterProgram instructions in Lean. -/
@[expose] public section
namespace NFCS149.PostfixData
open NFCS149.Postfix
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def entry : Calculus.Row → Nat
  | .konst => 30000
  | .tester => 30143
  | .extensional => 30360
  | .congruence => 30812
  | .composition => 30999
  | .transitivity => 31279
  | .cantorian => 31467

def finish : Calculus.Row → Nat
  | .konst => 30143
  | .tester => 30360
  | .extensional => 30812
  | .congruence => 30999
  | .composition => 31279
  | .transitivity => 31467
  | .cantorian => 3000

def script : Calculus.Row → Script
  | .konst => [(.zero, 30011), (.zero, 30022), (.cache, 30038), (.apply, 30056), (.successor, 30057), (.apply, 30075), (.rank, 30091), (.apply, 30109), (.cache, 30125), (.apply, 30143)]
  | .tester => [(.parameter, 30159), (.cache, 30175), (.apply, 30193), (.zero, 30204), (.cache, 30220), (.apply, 30238), (.successor, 30239), (.parameter, 30255), (.apply, 30273), (.rank, 30289), (.apply, 30307), (.rank, 30323), (.apply, 30341), (.apply, 30359), (.successor, 30360)]
  | .extensional => [(.zero, 30371), (.cache, 30387), (.cache, 30403), (.parameter, 30419), (.apply, 30437), (.successor, 30438), (.apply, 30456), (.apply, 30474), (.successor, 30475), (.parameter, 30491), (.cache, 30507), (.parameter, 30523), (.apply, 30541), (.successor, 30542), (.apply, 30560), (.apply, 30578), (.rank, 30594), (.parameter, 30610), (.apply, 30628), (.apply, 30646), (.zero, 30657), (.cache, 30673), (.apply, 30691), (.successor, 30692), (.parameter, 30708), (.apply, 30726), (.rank, 30742), (.cache, 30758), (.apply, 30776), (.apply, 30794), (.apply, 30812)]
  | .congruence => [(.rank, 30828), (.parameter, 30844), (.apply, 30862), (.rank, 30878), (.cache, 30894), (.apply, 30912), (.parameter, 30928), (.cache, 30944), (.apply, 30962), (.apply, 30980), (.apply, 30998), (.successor, 30999)]
  | .composition => [(.zero, 31010), (.successor, 31011), (.parameter, 31027), (.apply, 31045), (.rank, 31061), (.apply, 31079), (.cache, 31095), (.apply, 31113), (.parameter, 31129), (.zero, 31140), (.cache, 31156), (.apply, 31174), (.successor, 31175), (.apply, 31193), (.rank, 31209), (.cache, 31225), (.apply, 31243), (.apply, 31261), (.apply, 31279)]
  | .transitivity => [(.rank, 31295), (.parameter, 31311), (.apply, 31329), (.rank, 31345), (.cache, 31361), (.apply, 31379), (.parameter, 31395), (.cache, 31411), (.apply, 31429), (.apply, 31447), (.successor, 31448), (.apply, 31466), (.successor, 31467)]
  | .cantorian => [(.zero, 31478), (.rank, 31494), (.rank, 31510), (.rank, 31526), (.apply, 31544), (.successor, 31545), (.zero, 31556), (.apply, 31574), (.apply, 31592), (.apply, 31610), (.successor, 31611), (.rank, 31627), (.zero, 31638), (.rank, 31654), (.rank, 31670), (.zero, 31681), (.rank, 31697), (.rank, 31713), (.rank, 31729), (.apply, 31747), (.successor, 31748), (.zero, 31759), (.apply, 31777), (.apply, 31795), (.apply, 31813), (.successor, 31814), (.apply, 31832), (.rank, 31848), (.apply, 31866), (.zero, 31877), (.apply, 31895), (.apply, 31913), (.apply, 31931), (.successor, 31932), (.apply, 31950), (.apply, 31968), (.rank, 31984), (.cache, 32000), (.apply, 32018), (.apply, 32036), (.rank, 32052), (.rank, 32068), (.apply, 32086), (.successor, 32087), (.zero, 32098), (.cache, 32114), (.apply, 32132), (.successor, 32133), (.apply, 32151), (.apply, 3000)]

theorem code_checked (row : Calculus.Row) :
    Script.Code (script row) (entry row) (finish row) := by
  cases row <;> decide +kernel

theorem letters_checked (row : Calculus.Row) :
    Calculus.letters? row = some ((script row).map (fun item => item.1.letter)) := by
  cases row <;> decide +kernel

end NFCS149.PostfixData
