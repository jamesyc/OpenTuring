module
public import OpenTuring.Calculus.GuardedHull.Transfer
public import OpenTuring.Calculus.CGB2.Distribution

public import Mathlib.Order.Zorn

/-! The canonical frame of a guarded hull proof predicate. Worlds
extend the theorems by local modus ponens only. The carrier can be
nonstandard. No recursion on its external order is needed. -/
@[expose] public section
namespace OpenTuring.Calculus.GuardedHull
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Calculus.SevenHead OpenTuring.Calculus.SevenHead.Generic
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {P : V → Prop}
noncomputable section
local infixr:60 " ⟹ " => cI
local notation "F" => ((1:V)+1)

namespace Rules
variable (R : Rules P)
include R

theorem comp {a b c : V} (f : P (a ⟹ b)) (g : P (b ⟹ c)) : P (a ⟹ c) :=
  R.mp (R.mp (RestrictedImplication.composition R.implication a b c).down f) g

theorem k (a b : V) : P (a ⟹ b ⟹ a) :=
  (RestrictedImplication.k R.implication a b).down

theorem identity (a : V) : P (a ⟹ a) :=
  R.mp (R.mp (RestrictedImplication.s R.implication a (a ⟹ a) a).down
    (R.k _ _)) (R.k _ _)

theorem explosion (b : V) : P (F ⟹ b) := by
  let p := (cQ 0 b ⟹ 0) ⟹ (0 : V)
  have th : P p := R.mp (R.k _ _) R.zero
  have r := R.mp (R.dist 0 0 b) (R.gen 0 th)
  exact R.comp (R.k F (cQ 0 0)) r

/-- Propositional contexts treat quantified expressions as atoms.
Only the separate distribution rule introduces actual binders. -/
def logic : Logic V where
  imp := cI
  eq := cE
  mem := cM
  bot := F
  all := fun _ a => a
  Prov := P
  mp a b := R.mp b a
  gen _ _ := id
  k := R.k
  s a b c := (RestrictedImplication.s R.implication a b c).down
  peirce a b := (RestrictedImplication.peirce R.implication a b).down
  r2 _ a b := R.identity (cI a b)
  h1 _ a := R.comp (RestrictedImplication.liftRight R.implication ⟨R.explosion a⟩
    (cI a F)).down (RestrictedImplication.peirce R.implication a F).down
  universalVacuity _ _ _ h := h

theorem quant (d : V) : CGB2.Distribution R.logic (cQ d) where
  gen := R.gen d
  rule a h := R.dist a d h

end Rules

/-- A complete local theory. Implication has its classical truth table. -/
structure World {P : V → Prop} (_R : Rules P) where
  holds : V → Prop
  thm : ∀ {a}, P a → holds a
  bot : ¬ holds (1+1)
  imp : ∀ {a b}, holds (cI a b) ↔ (holds a → holds b)

namespace World
variable {R : Rules P}

private def Closed (P : V → Prop) (s : Set V) : Prop :=
  (∀ {p}, P p → p ∈ s) ∧ ∀ {a b}, cI a b ∈ s → a ∈ s → b ∈ s

/-- Enlarge a closed set while omitting one specified code. -/
private theorem extend (R : Rules P) {s : Set V} {x : V} (hs : Closed P s) (hx : x ∉ s) :
    ∃ w : World R, (∀ p ∈ s, w.holds p) ∧ ¬ w.holds x := by
  let S : Set (Set V) := {t | Closed P t ∧ x ∉ t}
  have chain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ u ∈ S, ∀ t ∈ c, t ⊆ u := by
    intro c sub ch ne
    obtain ⟨s₀,hs₀⟩ := ne
    refine ⟨⋃₀ c, ⟨⟨fun {_} h => Set.mem_sUnion.mpr ⟨s₀,hs₀,(sub hs₀).1.1 h⟩,?_⟩,?_⟩,
      fun _ he => Set.subset_sUnion_of_mem he⟩
    · intro a b hab ha
      obtain ⟨u,hu,f⟩ := Set.mem_sUnion.mp hab
      obtain ⟨v,hv,g⟩ := Set.mem_sUnion.mp ha
      rcases ch.total hu hv with h | h
      · exact Set.mem_sUnion.mpr ⟨v,hv,(sub hv).1.2 (h f) g⟩
      · exact Set.mem_sUnion.mpr ⟨u,hu,(sub hu).1.2 f (h g)⟩
    · intro h
      obtain ⟨u,hu,q⟩ := Set.mem_sUnion.mp h
      exact (sub hu).2 q
  obtain ⟨m,sub,hm⟩ := zorn_subset_nonempty S chain s ⟨hs,hx⟩
  have closed : Closed P m := hm.1.1
  have missing {a : V} (ha : a ∉ m) : (a ⟹ x) ∈ m := by
    by_contra no
    let t : Set V := {b | (a ⟹ b) ∈ m}
    have mt : m ⊆ t := fun b hb => closed.2 (closed.1 (R.k b a)) hb
    have ok : t ∈ S := by
      refine ⟨⟨fun {_} h => mt (closed.1 h),?_⟩,no⟩
      intro b c h k
      exact closed.2 (closed.2 (closed.1 (R.logic.s a b c)) h) k
    exact ha (hm.2 ok mt (show a ∈ t from closed.1 (R.identity _)))
  have neg : (x ⟹ F) ∈ m := by
    by_contra no
    exact hm.1.2 (closed.2 (closed.1 (R.logic.peirce x F)) (missing no))
  have bot : F ∉ m := fun h => hm.1.2 (closed.2 (closed.1 (R.explosion x)) h)
  refine ⟨⟨(· ∈ m),closed.1,bot,?_⟩,fun _ h => sub h,hm.1.2⟩
  intro a b
  refine ⟨fun h => closed.2 h,fun f => ?_⟩
  by_cases ha : a ∈ m
  · exact closed.2 (closed.1 (R.k b a)) (f ha)
  have xb := closed.2 (closed.2 (closed.1
    (RestrictedImplication.composition R.implication x F b).down) neg) (closed.1 (R.explosion b))
  exact closed.2 (closed.2 (closed.1
    (RestrictedImplication.composition R.implication a x b).down) (missing ha)) xb

theorem valid_iff (R : Rules P) {p : V} : (∀ w : World R, w.holds p) ↔ P p := by
  refine ⟨fun h => ?_,fun hp w => w.thm hp⟩
  by_contra no
  obtain ⟨w,_,e⟩ := extend R (s := {a | P a}) ⟨fun q => q,R.mp⟩ no
  exact e (h w)

def Step (w : World R) (i : V) (v : World R) := ∀ {p}, w.holds (cQ i p) → v.holds p

theorem box {w : World R} {i p : V} :
    w.holds (cQ i p) ↔ ∀ v, w.Step i v → v.holds p := by
  refine ⟨fun h _ r => r h,fun h => ?_⟩
  by_contra no
  have closed : Closed P {x | w.holds (cQ i x)} :=
    ⟨fun hp => w.thm (R.gen i hp),fun {a b} f x =>
      w.imp.mp (w.imp.mp (w.thm ((R.quant i).forall_mp a b)) f) x⟩
  obtain ⟨v,sub,e⟩ := extend R closed no
  exact e (h v (fun {_} hp => sub _ hp))

theorem Step.symm {w v : World R} {i : V} (h : w.Step i v) : v.Step i w := by
  intro p hp
  apply w.imp.mp (w.thm ((R.quant i).exists_all p))
  exact w.imp.mpr fun hn => (v.bot (v.imp.mp (h hn) hp)).elim

def notCode (p : V) := p ⟹ F
def both (p q : V) := notCode (p ⟹ notCode q)
def dia (i p : V) := notCode (cQ i (notCode p))

variable {w : World R} {i p q : V}
@[simp] theorem neg : w.holds (notCode p) ↔ ¬ w.holds p := by
  rw [notCode,w.imp]
  exact ⟨fun h x => w.bot (h x),fun h x => (h x).elim⟩

@[simp] theorem and_iff : w.holds (both p q) ↔ w.holds p ∧ w.holds q := by
  classical
  simp only [both,neg,w.imp]
  tauto

@[simp] theorem diamond : w.holds (dia i p) ↔ ∃ v, w.Step i v ∧ v.holds p := by
  classical
  simp only [dia,neg,box]
  push Not
  rfl

theorem pad (R : Rules P) (p b : V) :
    ∃ c : V, b < c ∧ ∀ w : World R, w.holds c ↔ w.holds p := by
  refine ⟨(b ⟹ b) ⟹ p,lt_trans (left_lt _ _) (left_lt _ _),fun w => ?_⟩
  rw [w.imp]
  exact ⟨fun h => h (w.thm (R.identity b)),fun h _ => h⟩

end World
end
end OpenTuring.Calculus.GuardedHull
