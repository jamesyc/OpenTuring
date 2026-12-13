module
public import Std

/-! Abstract formula constructors and the seven-head formula schemes. -/
@[expose] public section
namespace OpenTuring.Calculus.SevenHead.Generic
universe u

/-- The code constructors. `all x a` quantifies label `x` in `a`. -/
structure Codes (X : Type u) where
  imp : X → X → X
  mem : X → X → X
  eq : X → X → X
  all : X → X → X
  bot : X

namespace Codes
variable {X : Type u} (K : Codes X)

def neg (a : X) : X := K.imp a K.bot
def and (a b : X) : X := K.neg (K.imp a (K.neg b))
def or (a b : X) : X := K.imp (K.neg a) b
def ex (x a : X) : X := K.neg (K.all x (K.neg a))
def iff (a b : X) : X := K.and (K.imp a b) (K.imp b a)

def head1 (d h : X) : X := K.imp (K.ex d (K.all d h)) h
def head2 (d a h : X) : X := K.imp (K.all d (K.all a h)) (K.all a (K.all d h))
def head3 (h d a : X) : X := K.imp (K.mem h d) (K.imp (K.eq h a) (K.mem a d))
def head4 (h d a : X) : X := K.imp (K.eq h d) (K.imp (K.mem a h) (K.mem a d))
def head5 (d h : X) : X := K.ex d (K.eq h d)
def head6 (d a h : X) : X := K.imp (K.all d a) (K.imp (K.all d (K.imp a h)) (K.all d h))
def rho8 (a b c u : X) : X := K.imp (K.imp (K.imp c u) a) (K.imp (K.imp a c) (K.imp b c))

def eqVac (a b c : X) : X := K.imp (K.eq a b) (K.all c (K.eq a b))
def memVac (a b c : X) : X := K.imp (K.mem a b) (K.all c (K.mem a b))
/-- The negative matrix holds on every member of the candidate hull. -/
def matrixOnMembers (matrix target : X) : X :=
  K.all target (K.imp (K.mem target matrix) matrix)

/-- The hull contains a witness whenever one exists. -/
def witnessesCovered (matrix target : X) : X :=
  K.all target (K.imp (K.matrixOnMembers matrix target) matrix)

/-- Every hull member has a predecessor and all its subsets are covered. -/
def hullClosed (matrix target source : X) : X :=
  let subset := K.all matrix (K.imp (K.mem matrix source) (K.mem matrix target))
  let covered := K.all source (K.imp subset (K.witnessesCovered matrix target))
  K.all target (K.imp (K.all source (K.imp covered matrix)) (K.neg (K.mem target matrix)))

def gateBody (matrix target source : X) : X :=
  K.imp (K.witnessesCovered matrix target) (K.neg (K.hullClosed matrix target source))

def qGate (a b c : X) : X := K.all c (K.gateBody c b a)
/-- The machine's gate instance; label `c` must differ from `a` and `b`. -/
def bundle (a b c : X) : X := K.neg (K.imp (K.eqVac a b c) (K.imp (K.memVac a b c) (K.qGate a b c)))

/-- The stack entries pushed by AX, in order from the new top of the stack. -/
def axImplicationHeads (a d h oldD : X) : List X :=
  [K.head6 d a h, K.head5 d h, K.head4 h d a, K.head3 h d a,
   K.head2 d a h, K.head1 d h, K.rho8 d a h oldD]

def axHeads (a d h oldD oldH : X) : List X :=
  K.axImplicationHeads a d h oldD ++ [K.all oldD oldH]

end Codes

end OpenTuring.Calculus.SevenHead.Generic
