module
public import OpenTuring.Calculus.GuardedHull.Schemes
public import OpenTuring.Calculus.CGB2.Codes

/-! Executable schemes in the native Cantor convention. -/
@[expose] public section
namespace OpenTuring.Calculus.GuardedHull.Native
export OpenTuring.Calculus.CGB2 (cI cQ cM cE cF cAxA7)

def distribution (a d h : Nat) := Scheme.distribution cI cQ cF a d h
def congruence (a d h : Nat) := Scheme.congruence cI cM cE a d h
def vacuity (a d h : Nat) := Scheme.vacuity cI cQ cM a d h
def cover (a d : Nat) := Scheme.cover cI cQ cM a d
def core (a d h : Nat) := Scheme.core cI cQ cM cE a d h
def gate (a d h : Nat) := Scheme.gate cI cQ cM cE cF a d h
def bundled (a d h : Nat) := Scheme.bundled cI cQ cM cE cF a d h

end OpenTuring.Calculus.GuardedHull.Native
