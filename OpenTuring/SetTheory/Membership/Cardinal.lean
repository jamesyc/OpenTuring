module
public import OpenTuring.SetTheory.Membership.Formulas
public import OpenTuring.Logic.RankSemantics

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.SetTheory.Membership

open OpenTuring.Logic.FirstOrder

variable {V : Type u} {E : V → V → Prop}

structure Injection (E : V → V → Prop) (source target graph : V) : Prop where
  functionOn : OpenTuring.SetTheory.Arithmetic.FunctionOn E graph source
  into : ∀ x y, OpenTuring.SetTheory.Arithmetic.At E graph x y → E y target
  unique : ∀ x y z, OpenTuring.SetTheory.Arithmetic.At E graph x z → OpenTuring.SetTheory.Arithmetic.At E graph y z → x = y

def Injects (E : V → V → Prop) (a b : V) : Prop := ∃ graph, Injection E a b graph

/-- Size comparison by an internal injection in each direction. -/
def MutuallyEmbeddable (E : V → V → Prop) (a b : V) : Prop := Injects E a b ∧ Injects E b a

private def injectionFormula (a b : Nat) : UncheckedSetFormula := open UncheckedSetFormula in
  someSet fun f => both (functionOn f a) (both
    (every fun x => every fun y => implies (graphValue f x y) (mem y b))
    (every fun x => every fun y => every fun z =>
      implies (graphValue f x z) (implies (graphValue f y z) (eq x y))))

private theorem injection_scope {d a b : Nat} (ha : a < d) (hb : b < d) :
    UncheckedSetFormula.Scoped d (injectionFormula a b) := by
  simp (disch := omega) only [injectionFormula, UncheckedSetFormula.scope_someSet, UncheckedSetFormula.scope_both,
    UncheckedSetFormula.scope_functionOn, UncheckedSetFormula.scope_every, UncheckedSetFormula.scope_impl,
    UncheckedSetFormula.scope_graphValue, UncheckedSetFormula.scope_mem, UncheckedSetFormula.scope_eq, and_self]

private theorem injection_holds {s : Nat → V} {v : V} {d a b : Nat} (ha : a < d) (hb : b < d) :
    UncheckedSetFormula.holds E (injectionFormula a b) d s v ↔ Injects E (s a) (s b) := by
  simp (disch := omega) only [injectionFormula, UncheckedSetFormula.holds_someSet, UncheckedSetFormula.holds_both,
    UncheckedSetFormula.holds_functionOn, UncheckedSetFormula.holds_every, UncheckedSetFormula.holds_implies,
    UncheckedSetFormula.holds_graphValue, UncheckedSetFormula.holds_mem, UncheckedSetFormula.holds_eq,
    OpenTuring.Store.get_set, OpenTuring.Store.get_set_other]
  exact exists_congr fun _ => ⟨fun ⟨hf, into, inj⟩ => ⟨hf, into, inj⟩,
    fun h => ⟨h.functionOn, h.into, h.unique⟩⟩

theorem mutuallyEmbeddable_pure : PureBinary E (MutuallyEmbeddable E) := by
  let body := UncheckedSetFormula.both (injectionFormula 1 0) (injectionFormula 0 1)
  have scope : UncheckedSetFormula.Scoped 2 body :=
    ⟨injection_scope (by decide) (by decide), injection_scope (by decide) (by decide)⟩
  refine PureBinary.of_formula (body 2) scope fun s =>
    (UncheckedSetFormula.eval_levels (default := s 0) body scope).trans ?_
  exact (UncheckedSetFormula.holds_both ..).trans (and_congr (injection_holds (by decide) (by decide))
    (injection_holds (by decide) (by decide)))

/-- An ordinal representative is one way of supplying a set's well-orderability. -/
structure OrdinalRepresentative (E : V → V → Prop) (a o : V) : Prop where
  ordinal : Internal.OrdinalLike E o
  ordered : WellOrderOn E E o
  size : MutuallyEmbeddable E o a

structure InitialOrdinal (E : V → V → Prop) (a o : V) extends OrdinalRepresentative E a o : Prop where
  minimal : ∀ x, E x o → ¬MutuallyEmbeddable E x a

/-- Minimize below the supplied representative by pure Separation. -/
theorem initialOrdinal_exists (sep : Separation E (PureBinary E)) {a o : V}
    (rep : OrdinalRepresentative E a o) : ∃ k, InitialOrdinal E a k := by
  classical
  obtain ⟨candidates, spec⟩ := sep _ mutuallyEmbeddable_pure o a
  by_cases nonempty : ∃ i, E i candidates
  · have sub : Subset E candidates o := fun i hi => ((spec i).mp hi).1
    obtain ⟨k, member, least⟩ := rep.ordered.least candidates sub nonempty
    obtain ⟨hk, size⟩ := (spec k).mp member
    have within : Subset E k o := rep.ordinal.1 k hk
    have order : WellOrderOn E E k := {
      irrefl := fun x hx => rep.ordered.irrefl x (within x hx)
      trans := fun x y z hx hy hz => rep.ordered.trans x y z (within x hx) (within y hy) (within z hz)
      compare := fun x y hx hy => rep.ordered.compare x y (within x hx) (within y hy)
      least := fun b hb => rep.ordered.least b (fun x hx => within x (hb x hx)) }
    refine ⟨k, ⟨⟨⟨rep.ordinal.2 k hk, fun x hx => rep.ordinal.2 x (within x hx)⟩, order, size⟩, ?_⟩⟩
    intro x hx eqsize
    rcases least x ((spec x).mpr ⟨within x hx, eqsize⟩) with rfl | before
    · exact rep.ordered.irrefl k hk hx
    · exact rep.ordered.irrefl k hk (rep.ordered.trans k x k hk (within x hx) hk before hx)
  · exact ⟨o, rep, fun x hx same => nonempty ⟨x, (spec x).mpr ⟨hx, same⟩⟩⟩

end OpenTuring.SetTheory.Membership
