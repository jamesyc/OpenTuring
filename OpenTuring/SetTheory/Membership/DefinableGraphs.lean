module
public import OpenTuring.SetTheory.Membership.Formulas
public import OpenTuring.SetTheory.Membership.PairFormulas

/-! Collecting pure definable relations into graphs uses only extensionality,
pairing, and Replacement for the specified pure membership language. -/
@[expose] public section
namespace OpenTuring.SetTheory.Membership

open OpenTuring.Logic.Membership OpenTuring.Logic.FirstOrder OpenTuring.SetTheory.Arithmetic

variable {V : Type u} {E : V → V → Prop}

private def pairRelIndex : Nat → Nat
  | 0 => 1
  | 1 => 0
  | i+2 => i+3

theorem PureBinary.paired {P : V → V → Prop} (hP : PureBinary E P) (default : V) :
    PureBinary E (fun x p => ∃ y, P x y ∧ OrderedPair E x y p) := by
  obtain ⟨n, p, env, mean⟩ := hP.to_scoped default
  let rel : ScopedFormula (n+3) := ⟨rename pairRelIndex p.formula, rename_bounded p.formula p.bound pairRelIndex (by
    intro i hi
    rcases i with _ | ⟨_ | i⟩
    · simp [pairRelIndex]
    · simp [pairRelIndex]
    · change i+3 < n+3
      omega)⟩
  let body : ScopedFormula (n+2) := ScopedFormula.ex (ScopedFormula.both rel
    (ScopedFormula.orderedPair (1 : Fin (n+3)) 0 2))
  refine PureBinary.of_scoped body env ?_
  intro x t
  change (∃ y, eval E rel.formula (pushValue (pushValue (pushValue env t) x) y) ∧
    eval E (ScopedFormula.orderedPair (1 : Fin (n+3)) 0 2).formula
      (pushValue (pushValue (pushValue env t) x) y)) ↔ _
  apply exists_congr
  intro y
  constructor
  · rintro ⟨hr, hpair⟩
    refine ⟨(mean x y).mp ?_, ?_⟩
    · have he := (OpenTuring.Logic.Membership.eval_rename E p.formula pairRelIndex _).mp hr
      have henv : pushValue (pushValue (pushValue env t) x) y ∘ pairRelIndex =
          pushValue (pushValue env y) x := by funext i; rcases i with _ | ⟨_ | i⟩ <;> rfl
      rwa [henv] at he
    · exact (ScopedFormula.eval_formula_orderedPair _ _ _).mp hpair
  · rintro ⟨hr, hpair⟩
    refine ⟨?_, (ScopedFormula.eval_formula_orderedPair _ _ _).mpr hpair⟩
    apply (OpenTuring.Logic.Membership.eval_rename E p.formula pairRelIndex _).mpr
    have henv : pushValue (pushValue (pushValue env t) x) y ∘ pairRelIndex =
        pushValue (pushValue env y) x := by funext i; rcases i with _ | ⟨_ | i⟩ <;> rfl
    rw [henv]
    exact (mean x y).mpr hr

/-- Collect a definable, single-valued relation on a set-sized domain into an
actual member of the model, with its graph correct at every internal index. -/
theorem graph_of_definable (extensional : Internal.Extensional E) (pairs : Pairing E)
    (replacement : Replacement E (PureBinary E)) {P : V → V → Prop} (hP : PureBinary E P)
    (d : V) (unique : ∀ x, E x d → ∀ y z, P x y → P x z → y = z)
    (total : ∀ x, E x d → ∃ y, P x y) :
    ∃ f, FunctionOn E f d ∧ ∀ x y, At E f x y ↔ E x d ∧ P x y := by
  obtain ⟨f, hf⟩ := replacement _ ((hP.restrictDomain d).paired d) (by
    rintro x p q ⟨y,⟨hx,hy⟩,hp⟩ ⟨z,⟨_,hz⟩,hq⟩
    have eq := unique x hx y z hy hz
    subst z
    exact Internal.orderedPair_unique extensional hp hq) d
  have char (x y : V) : At E f x y ↔ E x d ∧ P x y := by
    constructor
    · rintro ⟨p, hp, hxy⟩
      obtain ⟨t, ht, z, ⟨_,hz⟩, htz⟩ := (hf p).mp hp
      obtain ⟨rfl,rfl⟩ := Internal.orderedPair_injective hxy htz
      exact ⟨ht,hz⟩
    · rintro ⟨hx, hy⟩
      obtain ⟨p,hp⟩ := Internal.orderedPair_exists pairs x y
      exact ⟨p,(hf p).mpr ⟨x,hx,y,⟨hx,hy⟩,hp⟩,hp⟩
  refine ⟨f, ⟨?_,?_⟩, char⟩
  · intro x hx
    obtain ⟨y,hy⟩ := total x hx
    exact ⟨y,(char _ _).mpr ⟨hx,hy⟩,fun z hz => unique x hx z y ((char _ _).mp hz).2 hy⟩
  · intro p hp
    obtain ⟨t, ht, z, _, htz⟩ := (hf p).mp hp
    exact ⟨t,z,ht,htz⟩

/-- A projected coordinate has a single-valued formula and the displayed value on the domain. -/
def DefinableOn (E : V → V → Prop) (dom : V) (f : V → V) : Prop :=
  ∃ P, PureBinary E P ∧ (∀ x, E x dom → ∀ y z, P x y → P x z → y = z) ∧
    ∀ x, E x dom → P x (f x)

theorem collect_values (extensional : Internal.Extensional E) (pairs : Pairing E)
    (replacement : Replacement E (PureBinary E)) {d : V} {f : V → V} (h : DefinableOn E d f) :
    ∃ g, FunctionOn E g d ∧ ∀ i, E i d → At E g i (f i) := by
  obtain ⟨P, hP, hsingle, hv⟩ := h
  obtain ⟨g,hg,hchar⟩ := graph_of_definable extensional pairs replacement hP d hsingle (fun i hi => ⟨_,hv i hi⟩)
  exact ⟨g,hg,fun i hi => (hchar _ _).mpr ⟨hi,hv i hi⟩⟩

end OpenTuring.SetTheory.Membership
