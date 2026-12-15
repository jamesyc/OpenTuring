module
public import OpenTuring.SetTheory.Classes.FiniteFormulaCompiler
public import OpenTuring.Theory.ZF.Adapters.FoundationContext
public import OpenTuring.SetTheory.Arithmetic.SetPrimitives
public import Foundation.FirstOrder.SetTheory.Ordinal

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.SetTheory

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.FirstOrder

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "memRel" => (fun x y : V => x ∈ y)

structure CodedSelfEmbedding (w domain graph : V) : Prop where
  omega : OpenTuring.SetTheory.Arithmetic.Omega memRel w
  maps : Internal.FunctionInto memRel graph domain domain
  elementary : Internal.InternallyElementaryOn memRel w domain graph

/-- Internal elementarity is witnessed also for the restrictions to fixed
transitive member sets. The last relation specifies the exact graph of each
restriction and allows the property to pass to further restrictions. -/
structure RestrictableEmbedding (w domain graph : V) : Prop where
  embedding : CodedSelfEmbedding w domain graph
  restricts : ∀ M, M ∈ domain → IsTransitive M → OpenTuring.SetTheory.Arithmetic.At memRel graph M M →
    ∃ smaller, CodedSelfEmbedding w M smaller ∧
      ∀ x y, OpenTuring.SetTheory.Arithmetic.At memRel smaller x y ↔ x ∈ M ∧ y ∈ M ∧ OpenTuring.SetTheory.Arithmetic.At memRel graph x y

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem RestrictableEmbedding.restrict {w D j : V} (h : RestrictableEmbedding w D j)
    (transD : IsTransitive D) {M : V} (inside : M ∈ D) (transM : IsTransitive M)
    (fixed : OpenTuring.SetTheory.Arithmetic.At memRel j M M) :
    ∃ smaller, RestrictableEmbedding w M smaller ∧
      ∀ x y, OpenTuring.SetTheory.Arithmetic.At memRel smaller x y ↔ x ∈ M ∧ y ∈ M ∧ OpenTuring.SetTheory.Arithmetic.At memRel j x y := by
  obtain ⟨r, maps, reads⟩ := h.restricts M inside transM fixed
  refine ⟨r, ⟨maps, ?_⟩, reads⟩
  intro N subset transN fixedN
  have fixedN' := ((reads N N).mp fixedN).2.2
  obtain ⟨s, smaller, smallerReads⟩ :=
    h.restricts N (transD.transitive M inside N subset) transN fixedN'
  refine ⟨s, smaller, fun x y => (smallerReads x y).trans ?_⟩
  constructor
  · rintro ⟨hx,hy,atJ⟩
    exact ⟨hx,hy,(reads x y).mpr
      ⟨transM.transitive N subset x hx,transM.transitive N subset y hy,atJ⟩⟩
  · rintro ⟨hx,hy,atR⟩
    exact ⟨hx,hy,((reads x y).mp atR).2.2⟩

namespace CodedSelfEmbedding

variable {w domain graph : V} (emb : CodedSelfEmbedding w domain graph)

noncomputable def image (x : {x : V // x ∈ domain}) : {y : V // y ∈ domain} :=
  let read := emb.maps.1.1 x.val x.property
  ⟨Classical.choose read, emb.maps.2 x.val x.property _ (Classical.choose_spec read).1⟩

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem image_at (x : {x : V // x ∈ domain}) : OpenTuring.SetTheory.Arithmetic.At memRel graph x.val (emb.image x).val :=
  (Classical.choose_spec (emb.maps.1.1 x.val x.property)).1

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem image_eq_iff (x : {x : V // x ∈ domain}) (y : V) :
    (emb.image x).val = y ↔ OpenTuring.SetTheory.Arithmetic.At memRel graph x.val y := by
  constructor
  · intro eq
    exact eq ▸ emb.image_at x
  · intro value
    obtain ⟨_, _, unique⟩ := emb.maps.1.1 x.val x.property
    exact (unique _ (emb.image_at x)).trans (unique _ value).symm

theorem preserves_builder (p : UncheckedSetFormula) (n : Nat) (scope : UncheckedSetFormula.Scoped n p)
    (env : Nat → {x : V // x ∈ domain}) (default : {x : V // x ∈ domain}) :
    UncheckedSetFormula.holds (fun x y : {x : V // x ∈ domain} => x.val ∈ y.val) p n env default ↔
      UncheckedSetFormula.holds (fun x y : {x : V // x ∈ domain} => x.val ∈ y.val)
        p n (emb.image ∘ env) (emb.image default) := by
  let args := UncheckedSetFormula.assignment n env default
  let mapped := UncheckedSetFormula.assignment n (emb.image ∘ env) (emb.image default)
  have mappedEq (i : Nat) : mapped i = emb.image (args i) := by
    by_cases hi : i < n <;> simp [args, mapped, UncheckedSetFormula.assignment, hi]
  have preserves := (zfContext (V := V)).embedding_preserves_formula emb.omega emb.maps
    emb.elementary (p n) scope (Subtype.val ∘ args) (Subtype.val ∘ mapped)
    (fun i => (args i).property) (fun i => by
      change OpenTuring.SetTheory.Arithmetic.At memRel graph (args i).val (mapped i).val
      rw [mappedEq]
      exact emb.image_at _)
  exact ((p n).evalOn_subtype memRel (fun x => x ∈ domain) args).symm.trans
    (preserves.trans ((p n).evalOn_subtype memRel (fun x => x ∈ domain) mapped))

def argument2 (a b : {x : V // x ∈ domain}) : Nat → {x : V // x ∈ domain} :=
  fun i => if i = 0 then a else b

def argument3 (a b c : {x : V // x ∈ domain}) : Nat → {x : V // x ∈ domain}
  | 0 => a
  | 1 => b
  | _ + 2 => c

theorem preserves_mem (x y : {x : V // x ∈ domain}) :
    x.val ∈ y.val ↔ (emb.image x).val ∈ (emb.image y).val := by
  simpa only [UncheckedSetFormula.holds_mem _ 2 0 1 _ _ (by decide) (by decide),
    argument2, Function.comp_apply, ite_true, ite_eq_right (show (1 : Nat) ≠ 0 by decide)]
    using emb.preserves_builder (UncheckedSetFormula.mem 0 1) 2
      (UncheckedSetFormula.scope_mem (by decide) (by decide)) (argument2 x y) x

variable (transitive : IsTransitive domain)
include transitive

theorem preserves_subset (x y : {x : V // x ∈ domain}) :
    x.val ⊆ y.val ↔ (emb.image x).val ⊆ (emb.image y).val := by
  let body := UncheckedSetFormula.subset 0 1
  have meaning (a b : {a : V // a ∈ domain}) :
      UncheckedSetFormula.holds (fun x y : {x : V // x ∈ domain} => x.val ∈ y.val) body 2 (argument2 a b) a ↔
        a.val ⊆ b.val := by
    refine (UncheckedSetFormula.holds_subset (a := 0) (b := 1) (by decide) (by decide)).trans ?_
    change (∀ z : {x : V // x ∈ domain}, z.val ∈ a.val → z.val ∈ b.val) ↔ a.val ⊆ b.val
    exact ⟨fun all z hz => all ⟨z,transitive.transitive a.val a.property z hz⟩ hz,
      fun all z hz => all z.val hz⟩
  have preserved := emb.preserves_builder body 2
    (UncheckedSetFormula.scope_subset (by decide) (by decide)) (argument2 x y) x
  have maps : emb.image ∘ argument2 x y = argument2 (emb.image x) (emb.image y) := by
    funext i
    by_cases h : i = 0 <;> simp [argument2,h]
  rw [maps] at preserved
  exact (meaning x y).symm.trans (preserved.trans (meaning _ _))

theorem preserves_empty (x : {x : V // x ∈ domain}) :
    x.val = ∅ ↔ (emb.image x).val = ∅ := by
  let body := UncheckedSetFormula.empty 0
  have meaning (a : {a : V // a ∈ domain}) :
      UncheckedSetFormula.holds (fun x y : {x : V // x ∈ domain} => x.val ∈ y.val) body 1 (fun _ => a) a ↔ a.val = ∅ := by
    refine (UncheckedSetFormula.holds_empty (a := 0) (by decide)).trans (?_ : _ ↔ OpenTuring.SetTheory.Arithmetic.Empty memRel a.val)
      |>.trans (Arithmetic.empty_iff _)
    exact ⟨fun empty z hz => empty ⟨z,transitive.transitive a.val a.property z hz⟩ hz,
      fun empty z hz => empty z.val hz⟩
  have preserved := emb.preserves_builder body 1 (UncheckedSetFormula.scope_empty (by decide)) (fun _ => x) x
  exact (meaning x).symm.trans (preserved.trans (meaning _))

theorem preserves_successor (x y : {x : V // x ∈ domain}) :
    y.val = succ x.val ↔ (emb.image y).val = succ (emb.image x).val := by
  let body := UncheckedSetFormula.successor 0 1
  have meaning (a b : {a : V // a ∈ domain}) :
      UncheckedSetFormula.holds (fun x y : {x : V // x ∈ domain} => x.val ∈ y.val) body 2 (argument2 a b) a ↔
        b.val = succ a.val := by
    refine (UncheckedSetFormula.holds_successor (a := 0) (b := 1) (by decide) (by decide)).trans
      (?_ : _ ↔ OpenTuring.SetTheory.Arithmetic.Succ memRel a.val b.val) |>.trans (Arithmetic.succ_iff _ _)
    constructor
    · intro h z
      constructor
      · intro hz
        let p : {x : V // x ∈ domain} := ⟨z,transitive.transitive b.val b.property z hz⟩
        exact ((h p).mp hz).elim Or.inl (fun same => Or.inr (congrArg Subtype.val same))
      · rintro (hz | rfl)
        · exact (h ⟨z,transitive.transitive a.val a.property z hz⟩).mpr (Or.inl hz)
        · exact (h a).mpr (Or.inr rfl)
    · intro h z
      exact (h z.val).trans (or_congr Iff.rfl Subtype.ext_iff.symm)
  have preserved := emb.preserves_builder body 2
    (UncheckedSetFormula.scope_successor (by decide) (by decide)) (argument2 x y) x
  have maps : emb.image ∘ argument2 x y = argument2 (emb.image x) (emb.image y) := by
    funext i
    by_cases h : i = 0 <;> simp [argument2,h]
  rw [maps] at preserved
  exact (meaning x y).symm.trans (preserved.trans (meaning _ _))

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem absolute_pair (a b p : {x : V // x ∈ domain}) :
    OpenTuring.SetTheory.Arithmetic.Pair (fun x y : {x : V // x ∈ domain} => x.val ∈ y.val) a b p ↔
      OpenTuring.SetTheory.Arithmetic.Pair memRel a.val b.val p.val := by
  constructor
  · intro h z
    constructor
    · intro hz
      let q : {x : V // x ∈ domain} := ⟨z, transitive.transitive p.val p.property z hz⟩
      exact ((h q).mp hz).elim (fun eq => Or.inl (congrArg Subtype.val eq))
        (fun eq => Or.inr (congrArg Subtype.val eq))
    · intro hZ
      have belongs : z ∈ domain := hZ.elim (fun eq => eq.symm ▸ a.property)
        (fun eq => eq.symm ▸ b.property)
      exact (h ⟨z, belongs⟩).mpr (hZ.elim (fun eq => Or.inl (Subtype.ext eq))
        (fun eq => Or.inr (Subtype.ext eq)))
  · intro h z
    exact (h z.val).trans (or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm)

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem absolute_orderedPair (a b p : {x : V // x ∈ domain}) :
    OpenTuring.SetTheory.Arithmetic.OrderedPair (fun x y : {x : V // x ∈ domain} => x.val ∈ y.val) a b p ↔
      OpenTuring.SetTheory.Arithmetic.OrderedPair memRel a.val b.val p.val := by
  constructor
  · rintro ⟨aa, ab, first, second, pair⟩
    exact ⟨aa.val, ab.val, (absolute_pair transitive _ _ _).mp first,
      (absolute_pair transitive _ _ _).mp second, (absolute_pair transitive _ _ _).mp pair⟩
  · rintro ⟨aa, ab, first, second, pair⟩
    let firstPair : {x : V // x ∈ domain} :=
      ⟨aa, transitive.transitive p.val p.property aa ((pair aa).mpr (Or.inl rfl))⟩
    let secondPair : {x : V // x ∈ domain} :=
      ⟨ab, transitive.transitive p.val p.property ab ((pair ab).mpr (Or.inr rfl))⟩
    exact ⟨firstPair, secondPair, (absolute_pair transitive _ _ _).mpr first,
      (absolute_pair transitive _ _ _).mpr second, (absolute_pair transitive _ _ _).mpr pair⟩

theorem preserves_kpair (x y p : {x : V // x ∈ domain}) :
    p.val = ⟨x.val,y.val⟩ₖ ↔
      (emb.image p).val = ⟨(emb.image x).val,(emb.image y).val⟩ₖ := by
  let body := UncheckedSetFormula.orderedPair 0 1 2
  let env := argument3 x y p
  have meaning :=
    (UncheckedSetFormula.holds_orderedPair (E := (fun x y : {x : V // x ∈ domain} => x.val ∈ y.val))
      (d := 3) (env := env) (default := x) (a := 0) (b := 1) (p := 2)
      (by decide) (by decide) (by decide)).trans
      ((absolute_orderedPair transitive x y p).trans (Arithmetic.orderedPair_iff _ _ _))
  have meaning' :=
    (UncheckedSetFormula.holds_orderedPair (E := (fun x y : {x : V // x ∈ domain} => x.val ∈ y.val))
      (d := 3) (env := emb.image ∘ env) (default := emb.image x) (a := 0) (b := 1) (p := 2)
      (by decide) (by decide) (by decide)).trans
      ((absolute_orderedPair transitive (emb.image x) (emb.image y) (emb.image p)).trans
        (Arithmetic.orderedPair_iff _ _ _))
  exact meaning.symm.trans ((emb.preserves_builder body 3
    (UncheckedSetFormula.scope_orderedPair (by decide) (by decide) (by decide)) env x).trans meaning')

end CodedSelfEmbedding
end OpenTuring.SetTheory
