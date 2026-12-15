module
public import OpenTuring.Theory.NFU.CantorianSelectors
public import OpenTuring.SetTheory.Applicative.BooleanHeaders

/-! Algebraic evaluation of the constructed Cantorian range selector.
Its range is exactly the double constant functions over the internal domain;
the inverse permutations force every diagonal sample to pass. The local READ
law then gives one witness valid at every selector argument.
-/
@[expose] public section

namespace OpenTuring.Theory.NFU
open OpenTuring.Calculus.Applicative
open OpenTuring.Calculus.Applicative.Splitting
open OpenTuring.Calculus.Applicative.Stratified
open OpenTuring.SetTheory.Applicative.BooleanMembership

namespace SingletonPermutation
variable {A : Type u} {s : Signature A} [Nonempty A]
variable (ctx : BooleanContext s)
variable {model : SetModel (IsSet ctx) (Membership ctx)}
variable (perm : SingletonPermutation model)

/-- On the domain, the selected value is the second forward iterate. -/
theorem selectedValue_on_domain (base q : A) {b : A} (member : Membership ctx b perm.domain) :
    perm.selectedValue ctx base q b = perm.forward (perm.forward b) := by
  classical
  simp [selectedValue,member]

/-- The off-domain branch at a header decodes exactly its double constant
argument, and applies the inverse permutation. -/
theorem selectedValue_on_header (base q b : A)
    (retrieve : ∀x, s.app base (header s x) = K s x)
    (outside : ¬Membership ctx (header s (K s (K s b))) perm.domain) :
    perm.selectedValue ctx base q (header s (K s (K s b))) = perm.backward b := by
  classical
  simp only [selectedValue,outside,ite_false,retrieve,ctx.laws.k]

theorem selector_range {base q selector : A}
    (action : ∀t, s.app selector t = K s (K s (perm.selectedValue ctx base q t))) (t : A) :
    ∃b, Membership ctx b perm.domain ∧ s.app selector t = K s (K s b) :=
  ⟨perm.selectedValue ctx base q t,perm.selectedValue_mem ctx base q t,action t⟩

theorem selector_onto {base q selector : A}
    (action : ∀t, s.app selector t = K s (K s (perm.selectedValue ctx base q t)))
    {b : A} (member : Membership ctx b perm.domain) :
    s.app selector (perm.backward (perm.backward b)) = K s (K s b) := by
  rw [action,perm.selectedValue_on_domain ctx base q (perm.backward_mem _),
    perm.forward_backward (perm.backward_mem b),perm.forward_backward member]

theorem selector_read {base q selector : A}
    (action : ∀t, s.app selector t = K s (K s (perm.selectedValue ctx base q t)))
    (retrieve : ∀x, s.app base (header s x) = K s x)
    (outside : ∀b, ¬Membership ctx (header s (K s (K s b))) perm.domain) (b : A) :
    Readback.read s selector (K s (K s b)) = K s (K s (perm.backward b)) := by
  unfold Readback.read
  rw [action,perm.selectedValue_on_header ctx base q b retrieve (outside b)]

theorem selector_project {base q selector : A}
    (action : ∀t, s.app selector t = K s (K s (perm.selectedValue ctx base q t)))
    {b : A} (member : Membership ctx b perm.domain) :
    Readback.project s base selector (K s (K s b)) = K s (K s (perm.forward (perm.forward b))) := by
  unfold Readback.project
  rw [ctx.laws.k,ctx.laws.k,action,perm.selectedValue_on_domain ctx base q member]

/-- The R-P-R sample is the identity on every value of the actual selector. -/
theorem selector_sample {base q selector : A}
    (action : ∀t, s.app selector t = K s (K s (perm.selectedValue ctx base q t)))
    (retrieve : ∀x, s.app base (header s x) = K s x)
    (outside : ∀b, ¬Membership ctx (header s (K s (K s b))) perm.domain) (w : A) :
    Readback.sample s base selector w = Readback.initial s base selector w := by
  obtain ⟨b,member,value⟩ := perm.selector_range ctx action (s.app w base)
  change s.app selector (s.app w base) = K s (K s b) at value
  unfold Readback.sample
  change Readback.read s selector (Readback.project s base selector
    (Readback.read s selector (s.app selector (s.app w base)))) = s.app selector (s.app w base)
  rw [value,perm.selector_read ctx action retrieve outside,
    perm.selector_project ctx action (perm.backward_mem b),
    perm.selector_read ctx action retrieve outside,
    perm.forward_backward member,perm.backward_forward member]

/-- One local diagonal witness reads back the whole represented selector. -/
theorem selector_readback {base q selector : A}
    (action : ∀t, s.app selector t = K s (K s (perm.selectedValue ctx base q t)))
    (retrieve : ∀x, s.app base (header s x) = K s x)
    (outside : ∀b, ¬Membership ctx (header s (K s (K s b))) perm.domain)
    (localRead : Readback.Local s base) :
    ∃w, ∀t, s.app w (header s t) = s.app selector t := by
  obtain ⟨w,read⟩ := localRead selector
  exact ⟨w,read (perm.selector_sample ctx action retrieve outside w)⟩

end SingletonPermutation
end OpenTuring.Theory.NFU
