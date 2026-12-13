module

/-! The ordered implication and guarded hull schemes, independent of
the carrier and its pairing convention. -/
@[expose] public section
namespace OpenTuring.Calculus.GuardedHull.Scheme
universe u
variable {V : Type u} (cI cQ cM cE : V → V → V) (bot : V)

def cAxA7 (a d h u : V) := cI (cI (cI a u) d) (cI (cI d a) (cI h a))

def distribution (a d h : V) :=
  cI (cQ d (cI (cI (cQ d h) a) a)) (cI (cI (cQ d a) bot) h)

def congruence (a d h : V) :=
  let e := cE h d
  cI (cI (cI (cM a d) (cM a h)) (cI (cI (cM d a) (cM h a)) e)) e

def vacuity (a d h : V) :=
  let p := cI a (cM d h)
  cI p (cQ a p)

def cover (a d : V) :=
  cQ d (cI (cQ d (cI (cI (cM d a) a) a)) a)

def core (a d h : V) :=
  let sub := cQ a (cI (cM a d) (cM a h))
  let source := cQ h (cI (cQ h (cI sub (cover cI cQ cM a d))) a)
  let closure := cQ d (cI source (cM d a))
  cQ a (cQ d (cI closure (cI (cover cI cQ cM a d) (cE h d))))

def gate (a d h : V) := cI (core cI cQ cM cE a d h) bot

def bundled (a d h : V) :=
  cI (cI (congruence cI cM cE a d h) (cI (vacuity cI cQ cM a d h) (core cI cQ cM cE a d h))) bot

end OpenTuring.Calculus.GuardedHull.Scheme
