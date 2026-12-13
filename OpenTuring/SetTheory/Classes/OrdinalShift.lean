module
public import OpenTuring.SetTheory.Classes.TaggedPairs

@[expose] public section

/-! The flat pairing of Goldberg–Schlutzenberg, §3.2.
Shift the finite ordinals up by one. The image misses the empty set, so adding
the empty set to one of two images marks its coordinate. -/
namespace OpenTuring.SetTheory.Classes.FiniteGame.OrdinalShift
open Tagged

variable {A : Type u} {E : Relation A}

def Empty (E : Relation A) (x : A) := ∀ t, ¬ E t x
def Trans (E : Relation A) (x : A) := ∀ u, E u x → ∀ t, E t u → E t x
def Succ (E : Relation A) (x y : A) := ∀ t, E t y ↔ E t x ∨ t = x
def Pred (E : Relation A) (x : A) := Empty E x ∨ ∃ y, Succ E y x
def Small (E : Relation A) (x : A) :=
  Trans E x ∧ Pred E x ∧ ∀ t, E t x → Trans E t ∧ Pred E t

theorem empty_small {x} (h : Empty E x) : Small E x :=
  ⟨fun u hu => (h u hu).elim, Or.inl h, fun u hu => (h u hu).elim⟩

theorem succ_small {x y} (h : Small E x) (s : Succ E x y) : Small E y := by
  refine ⟨?_, Or.inr ⟨x, s⟩, ?_⟩
  · intro u hu t ht
    apply (s t).mpr
    rcases (s u).mp hu with hu | rfl
    · exact Or.inl (h.1 u hu t ht)
    · exact Or.inl ht
  · intro t ht
    rcases (s t).mp ht with ht | rfl
    · exact h.2.2 t ht
    · exact ⟨h.1, h.2.1⟩

/-- The external finite succession of the empty set. -/
inductive Numeral (E : Relation A) : A → Prop
  | zero {x} : Empty E x → Numeral E x
  | next {x y} : Numeral E x → Succ E x y → Numeral E y

theorem small_iff_numeral (wf : WellFounded E) (x : A) : Small E x ↔ Numeral E x := by
  constructor
  · induction x using wf.induction with
    | h x ih =>
      intro h
      rcases h.2.1 with he | ⟨y,hs⟩
      · exact .zero he
      · have yx := (hs y).mpr (Or.inr rfl)
        have hy := h.2.2 y yx
        exact .next (ih y yx ⟨hy.1, hy.2, fun t ht => h.2.2 t (h.1 y yx t ht)⟩) hs
  · intro hn
    induction hn with
    | zero hz => exact empty_small hz
    | next _ hs ih => exact succ_small ih hs

structure Domain (E : Relation A) where
  ext : Extensional E
  irrefl : ∀ x, ¬ E x x
  zero : A
  empty : Empty E zero
  next : ∀ x, Small E x → ∃ y, Succ E x y

variable (D : Domain E)
noncomputable def shift (x : A) : A := by
  classical
  exact if h : Small E x then (D.next x h).choose else x

theorem shift_small {x} (h : Small E x) : Succ E x (shift D x) := by
  classical
  simpa [shift,h] using (D.next x h).choose_spec
theorem shift_other {x} (h : ¬ Small E x) : shift D x = x := by
  classical
  simp [shift,h]

theorem shift_nonzero (x : A) : shift D x ≠ D.zero := by
  intro eq
  by_cases h : Small E x
  · exact D.empty x (eq ▸ (shift_small D h x).mpr (Or.inr rfl))
  · exact h ((shift_other D h).symm.trans eq ▸ empty_small D.empty)

theorem shift_injective {x y} (eq : shift D x = shift D y) : x = y := by
  by_cases hx : Small E x <;> by_cases hy : Small E y
  · have sx := shift_small D hx
    have sy : Succ E y (shift D x) := eq ▸ shift_small D hy
    rcases (sy x).mp ((sx x).mpr (Or.inr rfl)) with xy | done
    · rcases (sx y).mp ((sy y).mpr (Or.inr rfl)) with yx | done
      · exact (D.irrefl x (hx.1 y yx x xy)).elim
      · exact done.symm
    · exact done
  · exact (hy (eq.trans (shift_other D hy) ▸ succ_small hx (shift_small D hx))).elim
  · exact (hx (eq.symm.trans (shift_other D hx) ▸ succ_small hy (shift_small D hy))).elim
  · simpa [shift_other D hx, shift_other D hy] using eq

def allF {n} (p : Formula (n+1)) : Formula n := .imp (.ex (.imp p .bot)) .bot
def orF {n} (p q : Formula n) : Formula n := .imp (.imp p .bot) q
def biF {n} (p q : Formula n) := andF (.imp p q) (.imp q p)
private theorem all_eval {n} (p : Formula (n+1)) (v : Fin n → A) :
    (allF p).eval E v ↔ ∀ x, p.eval E (Fin.cases x v) := by
  classical
  simp [allF, Formula.eval]
theorem or_eval {n} (p q : Formula n) (v : Fin n → A) :
    (orF p q).eval E v ↔ p.eval E v ∨ q.eval E v := by
  classical
  change (¬ _ → _) ↔ _
  by_cases h : p.eval E v <;> simp [h]
private theorem bi_eval {n} (p q : Formula n) (v : Fin n → A) :
    (biF p q).eval E v ↔ (p.eval E v ↔ q.eval E v) := by
  rw [biF,and_eval]
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.mp,h.mpr⟩⟩

def sameF {n} (x y : Fin n) := allF (biF (.mem 0 x.succ) (.mem 0 y.succ))
theorem same_eval (ext : Extensional E) {n} (x y : Fin n) (v : Fin n → A) :
    (sameF x y).eval E v ↔ v x = v y := by
  simp only [sameF, all_eval, bi_eval, Formula.eval, Fin.cases_succ, Fin.cases_zero]
  exact ⟨fun h => ext h, fun h => by simp [h]⟩
def emptyF {n} (x : Fin n) := allF (.imp (.mem 0 x.succ) .bot)
def transF {n} (x : Fin n) :=
  allF (.imp (.mem 0 x.succ) (allF (.imp (.mem 0 1) (.mem 0 x.succ.succ))))
def succF {n} (x y : Fin n) :=
  allF (biF (.mem 0 y.succ) (orF (.mem 0 x.succ) (sameF 0 x.succ)))
def predF {n} (x : Fin n) := orF (emptyF x) (.ex (succF 0 x.succ))
def smallF {n} (x : Fin n) := andF (transF x) (andF (predF x)
  (allF (.imp (.mem 0 x.succ) (andF (transF 0) (predF 0)))))
def shiftF {n} (x y : Fin n) := orF (andF (smallF x) (succF x y))
  (andF (.imp (smallF x) .bot) (sameF y x))

include D in
private theorem succ_eval {n} (x y : Fin n) (v : Fin n → A) :
    (succF x y).eval E v ↔ Succ E (v x) (v y) := by
  simp only [succF,all_eval,bi_eval,or_eval,same_eval D.ext,Formula.eval]
  rfl
include D in
private theorem small_eval {n} (x : Fin n) (v : Fin n → A) :
    (smallF x).eval E v ↔ Small E (v x) := by
  simp only [smallF,transF,predF,emptyF,and_eval,or_eval,all_eval,succ_eval D,Formula.eval]
  rfl
private theorem shift_eval {n} (x y : Fin n) (v : Fin n → A) :
    (shiftF x y).eval E v ↔ v y = shift D (v x) := by
  simp only [shiftF,or_eval,and_eval,small_eval D,succ_eval D,same_eval D.ext,Formula.eval]
  by_cases h : Small E (v x)
  · simp [h]
    exact ⟨fun s => D.ext (fun t => (s t).trans (shift_small D h t).symm),
      fun eq => eq ▸ shift_small D h⟩
  · simp [h,shift_other D h]

def TagMembers (b : Bool) (x t : A) :=
  (∃ v, E v x ∧ t = shift D v) ∨ (b = true ∧ t = D.zero)

def tagBody {n} (b : Bool) (x t : Fin n) : Formula n :=
  orF (.ex (andF (.mem 0 x.succ) (shiftF 0 t.succ))) (if b then emptyF t else .bot)
theorem tagBody_eval {n} (b : Bool) (x t : Fin n) (v : Fin n → A) :
    (tagBody b x t).eval E v ↔ TagMembers D b (v x) (v t) := by
  have hz (u : A) : Empty E u ↔ u = D.zero :=
    ⟨fun h => D.ext fun i => ⟨fun hi => (h i hi).elim, fun hi => (D.empty i hi).elim⟩,
      fun h => h ▸ D.empty⟩
  cases b <;> simp only [tagBody,or_eval,and_eval,shift_eval D,Formula.eval,
    Bool.false_eq_true, false_and, or_false, TagMembers, true_and, ite_true, ite_false]
  · rfl
  · simp only [emptyF,all_eval,Formula.eval]
    change ((∃ z, E z (v x) ∧ v t = shift D z) ∨ Empty E (v t)) ↔ _
    simp only [hz]

def tagAt {n} (b : Bool) (x y : Fin n) : Formula n :=
  allF (biF (.mem 0 y.succ) (tagBody b x.succ 0))
theorem tagAt_eval {n} (b : Bool) (x y : Fin n) (v : Fin n → A) :
    (tagAt b x y).eval E v ↔ ∀ t, E t (v y) ↔ TagMembers D b (v x) t := by
  simp only [tagAt,all_eval,bi_eval,tagBody_eval D,Formula.eval]
  rfl

/-- The predicate has a representing set in the domain. -/
def Collects (E : Relation A) (p : A → Prop) := ∃ x, ∀ t, E t x ↔ p t

noncomputable def coding
    (tags : ∀ b x, Collects E (TagMembers D b x))
    (joins : ∀ x y, Collects E (fun t =>
      (∃ v, E v x ∧ ∀ u, E u t ↔ TagMembers D false v u) ∨
       ∃ v, E v y ∧ ∀ u, E u t ↔ TagMembers D true v u)) : UnionCoding E := by
  let tag (b) (x) := (tags b x).choose
  have graph b x y : (∀ u, E u y ↔ TagMembers D b x u) ↔ y = tag b x :=
    ⟨fun h => D.ext fun u => (h u).trans ((tags b x).choose_spec u).symm,
      fun h => h ▸ (tags b x).choose_spec⟩
  have mark b x : E D.zero (tag b x) ↔ b = true := by
    rw [(tags b x).choose_spec]
    simp [TagMembers, Ne.symm (shift_nonzero D _)]
  have body b x z : E (shift D z) (tag b x) ↔ E z x := by
    rw [(tags b x).choose_spec]
    simp only [TagMembers, shift_nonzero D, and_false, or_false]
    exact ⟨fun ⟨v,hv,eq⟩ => shift_injective D eq ▸ hv, fun h => ⟨z,h,rfl⟩⟩
  refine ⟨tag, (fun b => tagAt b 0 1), fun b x y => (tagAt_eval D b _ _ (two x y)).trans (graph b x y), ?_,
    fun x y => (joins x y).choose, ?_⟩
  · intro b c x y eq
    have bc := (mark b x).symm.trans (eq ▸ mark c y)
    exact ⟨by cases b <;> cases c <;> simp_all,
      D.ext fun z => (body b x z).symm.trans (eq ▸ body c y z)⟩
  · intro t x y
    simpa only [graph] using (joins x y).choose_spec t

/-- Definability with finitely many parameters from the stage. -/
def Definable (E : Relation A) (p : A → Prop) :=
  ∃ n, ∃ (φ : Formula (n+1)) (v : Fin n → A), ∀ t, φ.eval E (Fin.cases t v) ↔ p t

private theorem notWithin {p} (defp : Definable E p) (x : A) :
    Definable E (fun t => E t x ∧ ¬p t) := by
  obtain ⟨n,φ,v,h⟩ := defp
  let skip : Fin (n+1) → Fin (n+2) := Fin.cases 0 fun j => j.succ.succ
  refine ⟨n+1,andF (.mem 0 1) (.imp (φ.rename skip) .bot),Fin.cases x v,fun t => ?_⟩
  have env : Fin.cases t (Fin.cases x v) ∘ skip = Fin.cases t v := by
    funext i
    cases i using Fin.cases <;> rfl
  simp only [and_eval,Formula.eval,Formula.rename_eval,env,h]
  rfl

/-- Finite-rank membership is definable when the stage is all hereditarily
finite, or when it contains its own set of hereditarily finite objects. -/
theorem definable_whole_or_set {p : A → Prop}
    (h : (∀ t, p t) ∨ ∃ k, ∀ t, p t ↔ E t k) : Definable E p := by
  rcases h with all | ⟨k,hk⟩
  · exact ⟨0,.imp .bot .bot,Fin.elim0,fun t => ⟨fun _ => all t,fun _ h => h⟩⟩
  · exact ⟨1,.mem 0 1,fun _ => k,fun t => (hk t).symm⟩

/-- Foundation asserted *inside* the structure. -/
def Regular (E : Relation A) :=
  ∀ s, (∃ t, E t s) → ∃ t, E t s ∧ ∀ u, E u t → ¬E u s

/-- An internal Foundation argument on the bad members of x. No induction
over externally standard naturals or over the ambient relation occurs. -/
theorem small_induction {p : A → Prop} (reg : Regular E)
    (sep : ∀ x, Collects E (fun t => E t x ∧ ¬p t))
    (base : ∀ x, Empty E x → p x) (step : ∀ u v, p u → Succ E u v → p v)
    {x} (h : Small E x) : p x := by
  classical
  apply Classical.byContradiction
  intro bad
  rcases h.2.1 with empty | ⟨y,hy⟩
  · exact bad (base x empty)
  obtain ⟨s,hs⟩ := sep x
  have yx := (hy y).mpr (Or.inr rfl)
  have ny : ¬p y := fun py => bad (step y x py hy)
  obtain ⟨t,ht,min⟩ := reg s ⟨y,(hs y).mpr ⟨yx,ny⟩⟩
  obtain ⟨tx,nt⟩ := (hs t).mp ht
  rcases (h.2.2 t tx).2 with e | ⟨u,hu⟩
  · exact nt (base t e)
  · have ut := (hu u).mpr (Or.inr rfl)
    have pu : p u := by
      apply Classical.byContradiction
      intro nu
      exact min u ut ((hs u).mpr ⟨h.1 t tx u ut,nu⟩)
    exact nt (step u t pu hu)

/-- Finite levels have an abstract index F so this interface also applies to
the naturals *of the model*. Every bounded *definable* subset is collected.
The separate transitivity condition concerns the finite levels V_n. -/
structure Layers (E : Relation A) (F : Type v) (I : Type w) where
  finite : F → A → Prop
  infinite : I → A → Prop
  first : F
  next : F → F
  top : I
  whole : ∀ x, infinite top x
  earlier : I → I → Prop
  trans : ∀ n x, finite n x → ∀ t, E t x → finite n t
  power : ∀ n x, finite (next n) x ↔ ∀ t, E t x → finite n t
  included : ∀ i n x, finite n x → infinite i x
  bound : ∀ i x y, infinite i x → infinite i y →
    (∃ n, ∀ t, E t x ∨ E t y → finite n t) ∨
     ∃ j, earlier j i ∧ ∀ t, E t x ∨ E t y → infinite j t
  absorb : ∀ {i j}, earlier j i → ∀ x, (∀ t, E t x → infinite j t) → infinite i x
  collectFinite : ∀ n (p : A → Prop), Definable E p → (∀ t, p t → finite n t) → Collects E p
  collectEarlier : ∀ j, earlier j top → ∀ p : A → Prop, Definable E p →
    (∀ t, p t → infinite j t) → Collects E p

variable {F : Type v} {I : Type w} (H : Layers E F I)

include H in
private theorem separate (x : A) {p : A → Prop} (defp : Definable E p) :
    Collects E (fun t => E t x ∧ ¬p t) := by
  rcases H.bound H.top x x (H.whole x) (H.whole x) with ⟨n,hn⟩ | ⟨j,hj,hm⟩
  · exact H.collectFinite n _ (notWithin defp x) fun _ h => hn _ (Or.inl h.1)
  · exact H.collectEarlier j hj _ (notWithin defp x) fun _ h => hm _ (Or.inl h.1)

include H in
theorem irrefl_of_regular (ext : Extensional E) (reg : Regular E) (x : A) : ¬ E x x := by
  intro xx
  have form : Definable E (fun t => t ≠ x) := by
    refine ⟨1,.imp (sameF 0 1) .bot,fun _ => x,fun t => ?_⟩
    simp only [Formula.eval,same_eval ext]
    rfl
  obtain ⟨s,hs⟩ := separate H x form
  have xs := (hs x).mpr ⟨xx,fun ne => ne rfl⟩
  obtain ⟨u,us,min⟩ := reg s ⟨x,xs⟩
  have eq : u = x := Classical.byContradiction ((hs u).mp us).2
  subst u
  exact min x xx xs

private theorem succ_bound {n x y} (hx : H.finite n x) (s : Succ E x y) : H.finite (H.next n) y :=
  (H.power n y).mpr fun t ht => ((s t).mp ht).elim (H.trans n x hx t) (fun eq => eq ▸ hx)

variable (reg : Regular E) (defHF : Definable E (fun x => ∃ n, H.finite n x))

include reg defHF in
theorem finite_of_small {x} (hx : Small E x) : ∃ n, H.finite n x :=
  small_induction reg (fun t => separate H t defHF)
    (fun x he => ⟨H.next H.first,(H.power H.first x).mpr fun t h => (he t h).elim⟩)
    (fun _ _ ⟨n,hn⟩ s => ⟨H.next n,succ_bound H hn s⟩) hx

include reg defHF in
noncomputable def domain (ext : Extensional E) : Domain E := by
  let empty := H.collectFinite H.first (fun _ => False) ⟨0,.bot,Fin.elim0,fun _ => Iff.rfl⟩
    (fun _ h => h.elim)
  refine ⟨ext, irrefl_of_regular H ext reg, empty.choose, fun t => (empty.choose_spec t).mp, ?_⟩
  intro x hx
  obtain ⟨n, hn⟩ := finite_of_small H reg defHF hx
  apply H.collectFinite n (fun t => E t x ∨ t = x)
  · refine ⟨1,orF (.mem 0 1) (sameF 0 1),fun _ => x,fun t => ?_⟩
    simp only [or_eval,same_eval ext,Formula.eval]
    rfl
  · exact fun t h => h.elim (H.trans n x hn t) (fun eq => eq ▸ hn)

theorem shift_finite {n x} (hx : H.finite n x) : H.finite (H.next n) (shift D x) := by
  by_cases h : Small E x
  · exact succ_bound H hx (shift_small D h)
  · rw [shift_other D h]
    exact (H.power n x).mpr (H.trans n x hx)

include reg defHF in
theorem shift_infinite (i) {x} (hx : H.infinite i x) : H.infinite i (shift D x) := by
  by_cases h : Small E x
  · obtain ⟨n,hn⟩ := finite_of_small H reg defHF h
    exact H.included i (H.next n) _ (shift_finite D H hn)
  · simpa [shift_other D h] using hx

theorem tag_finite_members {n x b t} (bound : ∀ v, E v x → H.finite n v)
    (ht : TagMembers D b x t) : H.finite (H.next n) t := by
  rcases ht with ⟨v,h,rfl⟩ | ⟨_,rfl⟩
  · exact shift_finite D H (bound v h)
  · exact (H.power n _).mpr fun u hu => (D.empty u hu).elim

include reg defHF in
theorem tag_infinite_members {i x b t}
    (bound : ∀ v, E v x → H.infinite i v) (ht : TagMembers D b x t) : H.infinite i t := by
  rcases ht with ⟨v,h,rfl⟩ | ⟨_,rfl⟩
  · exact shift_infinite D H reg defHF i (bound v h)
  · exact H.included i (H.next H.first) _ ((H.power H.first _).mpr fun u hu => (D.empty u hu).elim)

theorem tag_finite {n b x y} (hx : H.finite n x)
    (hy : ∀ t, E t y ↔ TagMembers D b x t) : H.finite (H.next (H.next n)) y :=
  (H.power (H.next n) y).mpr fun _ ht =>
    tag_finite_members D H (H.trans n x hx) ((hy _).mp ht)

include reg defHF in
theorem tag_infinite (i) {b x y} (hx : H.infinite i x)
    (hy : ∀ t, E t y ↔ TagMembers D b x t) : H.infinite i y := by
  rcases H.bound i x x hx hx with ⟨n,hn⟩ | ⟨j,hj,hm⟩
  · exact H.included i (H.next (H.next n)) _ ((H.power (H.next n) y).mpr fun _ ht =>
      tag_finite_members D H (fun _ h => hn _ (Or.inl h)) ((hy _).mp ht))
  · exact H.absorb hj y fun _ ht =>
      tag_infinite_members D H reg defHF (fun _ h => hm _ (Or.inl h)) ((hy _).mp ht)

include reg defHF in
noncomputable def stageCoding (ext : Extensional E) : UnionCoding E := by
  let d := domain H reg defHF ext
  apply coding d
  · intro b x
    have form : Definable E (TagMembers d b x) :=
      ⟨1,tagBody b 1 0,fun _ => x,fun _ => tagBody_eval d b _ _ _⟩
    rcases H.bound H.top x x (H.whole x) (H.whole x) with ⟨n,hn⟩ | ⟨j,hj,hm⟩
    · exact H.collectFinite (H.next n) _ form fun _ =>
        tag_finite_members d H (fun _ h => hn _ (Or.inl h))
    · exact H.collectEarlier j hj _ form fun _ =>
        tag_infinite_members d H reg defHF (fun _ h => hm _ (Or.inl h))
  · intro x y
    let side (b : Bool) (i : Fin 4) : Formula 3 := .ex (andF (.mem 0 i) (tagAt b 0 1))
    have form : Definable E (fun t => (∃ v, E v x ∧ ∀ u, E u t ↔ TagMembers d false v u) ∨
          ∃ v, E v y ∧ ∀ u, E u t ↔ TagMembers d true v u) := by
      refine ⟨2,orF (side false 2) (side true 3),two x y,fun _ => ?_⟩
      simp only [or_eval,side,Formula.eval,and_eval,tagAt_eval d]
      rfl
    rcases H.bound H.top x y (H.whole x) (H.whole y) with ⟨n,hn⟩ | ⟨j,hj,hm⟩
    · apply H.collectFinite (H.next (H.next n)) _ form
      rintro t (⟨v,h,tag⟩ | ⟨v,h,tag⟩)
      · exact tag_finite d H (hn v (Or.inl h)) tag
      · exact tag_finite d H (hn v (Or.inr h)) tag
    · apply H.collectEarlier j hj _ form
      rintro t (⟨v,h,tag⟩ | ⟨v,h,tag⟩)
      · exact tag_infinite d H reg defHF j (hm v (Or.inl h)) tag
      · exact tag_infinite d H reg defHF j (hm v (Or.inr h)) tag

include reg defHF in
noncomputable def stagePairing (ext : Extensional E) : PairCoding E :=
  Tagged.pairing (stageCoding H reg defHF ext) ext

end OpenTuring.SetTheory.Classes.FiniteGame.OrdinalShift
