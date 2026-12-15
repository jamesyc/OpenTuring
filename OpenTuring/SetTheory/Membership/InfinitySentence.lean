module
public import OpenTuring.SetTheory.Membership.Infinity
public import OpenTuring.Logic.Membership.ScopedFormula

/-! A closed membership-language sentence for adjunction-family Infinity.
Its first clause deliberately includes every memberless object, matching
the neutral semantic definition in models that may have urelements. -/
@[expose] public section
namespace OpenTuring.SetTheory.Membership
open OpenTuring.Logic.Membership

namespace InfinitySyntax
open ScopedFormula

def empty {n : Nat} (a : Fin n) : ScopedFormula n :=
  all (neg (memAt 0 a.succ))

def adjoin {n : Nat} (a x result : Fin n) : ScopedFormula n :=
  all (iff (memAt 0 result.succ) (either (memAt 0 a.succ) (eqAt 0 x.succ)))

def sentence : Sentence :=
  ex (both
    (all (implies (empty 0) (memAt 0 1)))
    (both
      (all (all (all (implies (memAt 2 3) (implies (adjoin 2 1 0) (memAt 0 3))))))
      (all (implies (all (memAt 0 1)) (neg (memAt 0 1))))))

end InfinitySyntax

def adjunctionInfinitySentence : Sentence := InfinitySyntax.sentence

theorem eval_adjunctionInfinitySentence {V : Type u} {E : V → V → Prop} (env : Nat → V) :
    eval E adjunctionInfinitySentence.formula env ↔ AdjunctionInfinity E := by
  simp [adjunctionInfinitySentence,InfinitySyntax.sentence,InfinitySyntax.empty,
    InfinitySyntax.adjoin,ScopedFormula.ex,ScopedFormula.all,ScopedFormula.both,
    ScopedFormula.implies,ScopedFormula.iff,ScopedFormula.neg,ScopedFormula.falsity,
    ScopedFormula.either,ScopedFormula.memAt,ScopedFormula.eqAt,eval,pushValue,
    AdjunctionInfinity,OpenTuring.SetTheory.Arithmetic.Empty,Adjoin,iff_def]

end OpenTuring.SetTheory.Membership
