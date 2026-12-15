module
public import OpenTuring.Theory.NF.CanonicalNaturals
public import OpenTuring.Theory.NF.Arithmetic
public import OpenTuring.Logic.SetScope

/-! Fixed membership syntax for the finite-cardinal interpretation of
arithmetic. These formulas use the displayed canonical origin and natural
domain, rather than the von Neumann omega used by the ZF interpretation. -/
@[expose] public section
namespace OpenTuring.Theory.NF.ArithmeticFormula
open OpenTuring.Logic.Membership UncheckedSetFormula
open OpenTuring.SetTheory.Arithmetic OpenTuring.SetTheory.Membership
open OpenTuring.SetTheory.FiniteCardinal
variable {V : Type u} {E : V → V → Prop}

def adjoin (a x result : Nat) : UncheckedSetFormula :=
  every fun z => iff (mem z result) (either (mem z a) (eq z x))

def classSuccessor (n result : Nat) : UncheckedSetFormula :=
  every fun a => iff (mem a result)
    (someIn n fun b => someSet fun x => both (neg (mem x b)) (adjoin b x a))

def naturalClasses (origin domain : Nat) : UncheckedSetFormula :=
  both (mem origin domain) (both
    (eachIn domain fun n => every fun next => implies (classSuccessor n next) (mem next domain))
    (every fun a => implies (mem origin a)
      (implies (eachIn domain fun n => every fun next =>
        implies (mem n a) (implies (classSuccessor n next) (mem next a))) (subset domain a))))

def presentation (empty origin domain : Nat) : UncheckedSetFormula :=
  both (UncheckedSetFormula.empty empty)
    (both (unorderedPair empty empty origin) (naturalClasses origin domain))

theorem scope_adjoin {d a x result : Nat} (ha : a < d) (hx : x < d) (hr : result < d) :
    Scoped d (adjoin a x result) := by
  simp (disch := omega) only [adjoin, scope_every, scope_iff, scope_mem,
    scope_either, scope_eq, and_self]

theorem scope_classSuccessor {d n result : Nat} (hn : n < d) (hr : result < d) :
    Scoped d (classSuccessor n result) := by
  simp (disch := omega) only [classSuccessor, scope_every, scope_iff, scope_mem,
    scope_someIn, scope_someSet, scope_both, scope_neg, scope_adjoin, and_self]

theorem scope_naturalClasses {d origin domain : Nat} (hz : origin < d) (hd : domain < d) :
    Scoped d (naturalClasses origin domain) := by
  simp (disch := omega) only [naturalClasses, scope_both, scope_mem, scope_eachIn,
    scope_every, scope_impl, scope_classSuccessor, scope_subset, and_self]

theorem scope_presentation {d empty origin domain : Nat}
    (he : empty < d) (hz : origin < d) (hd : domain < d) :
    Scoped d (presentation empty origin domain) := by
  simp only [presentation, scope_both, scope_empty he, scope_pair he he hz,
    scope_naturalClasses hz hd, and_self]

variable {d : Nat} {env : Nat → V} {default : V}

theorem holds_adjoin {a x result : Nat} (ha : a < d) (hx : x < d) (hr : result < d) :
    holds E (adjoin a x result) d env default ↔ Adjoin E (env a) (env x) (env result) := by
  simp (disch := omega) only [adjoin, holds_every, holds_iff, holds_mem, holds_either,
    holds_eq, OpenTuring.Store.get_set, OpenTuring.Store.get_set_other, Adjoin]

theorem holds_classSuccessor {n result : Nat} (hn : n < d) (hr : result < d) :
    holds E (classSuccessor n result) d env default ↔ Successor E (env n) (env result) := by
  simp (disch := omega) only [classSuccessor, holds_every, holds_iff, holds_mem,
    holds_someIn, holds_someSet, holds_both, holds_neg, holds_adjoin,
    OpenTuring.Store.get_set, OpenTuring.Store.get_set_other, Successor, SuccessorMember]

theorem holds_naturalClasses {origin domain : Nat} (hz : origin < d) (hd : domain < d) :
    holds E (naturalClasses origin domain) d env default ↔ NaturalClasses E (env origin) (env domain) := by
  simp (disch := omega) only [naturalClasses, holds_both, holds_mem, holds_eachIn,
    holds_every, holds_implies, holds_classSuccessor, holds_subset,
    OpenTuring.Store.get_set, OpenTuring.Store.get_set_other]
  constructor
  · rintro ⟨initial,closed,induction⟩
    exact ⟨initial,fun n next member successor => closed n member next successor,
      fun a base step => induction a base (fun n member next => step n next member)⟩
  · intro h
    exact ⟨h.zero_mem,fun n member next => h.successor_mem n next member,
      fun a base step => h.induction a base (fun n next member => step n member next)⟩

theorem holds_presentation {empty origin domain : Nat}
    (he : empty < d) (hz : origin < d) (hd : domain < d) :
    holds E (presentation empty origin domain) d env default ↔
      Empty E (env empty) ∧ Pair E (env empty) (env empty) (env origin) ∧
        NaturalClasses E (env origin) (env domain) := by
  simp only [presentation, holds_both, holds_empty he,
    holds_unorderedPair he he hz, holds_naturalClasses hz hd]

theorem successor_iff (model : SetModel E) (x y : V) :
    Successor E x y ↔ model.classSuccessor x = y :=
  ⟨fun spec => (model.classSuccessor_spec x).unique model.extensional spec,
    fun same => same ▸ model.classSuccessor_spec x⟩

end OpenTuring.Theory.NF.ArithmeticFormula
