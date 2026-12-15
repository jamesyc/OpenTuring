module
public import Std

/-! Finite splitting of proper applicative congruences.

Adapted from `predecessor/lean/Rising.lean` at commit
0a48d27d6ff5535919a567d3fdd8f3d33e9c9f1b; see OpenTuring/NOTICE.md.

The proofs use only the displayed positive algebra equations. Finite splitting
preserves every pre-existing positive relation fact by inclusion.
-/
@[expose] public section
universe u
namespace OpenTuring.Calculus.Applicative.Splitting
structure Signature (A : Type u) where
 tester : A
 constant : A → A
 substitution : A
 app : A → A → A
 argument : A → A → A
variable {A : Type u} (s : Signature A)
local infixl:70 " ⋆ " => s.app
def K (x : A) := s.constant x
def S := s.substitution
def T (x y : A) := s.tester ⋆ (K s x) ⋆ y
def I := S s ⋆ (S s ⋆ S s ⋆ S s) ⋆ S s
structure Congruence (R : A → A → Prop) : Prop where
 refl : ∀ x, R x x
 sym : ∀ ⦃x y⦄, R x y → R y x
 tr : ∀ ⦃x y z⦄, R x y → R y z → R x z
 ap : ∀ ⦃x y u v⦄, R x y → R u v → R (x ⋆ u) (y ⋆ v)
def Proper (R : A → A → Prop) := ¬∀ x y,R x y
def Below (R U : A → A → Prop) := ∀ ⦃a b⦄, R a b → U a b
def Project (R : A → A → Prop) (x y a b : A) := R (T s x y ⋆ a) (T s x y ⋆ b)
def Split (R : A → A → Prop) (x y : A) := R x y ∨ ∀ u v, Project s R x y u v

def comp (a b : A) := S s ⋆ K s a ⋆ b
def G (a : A) := S s ⋆ (comp s (S s) s.tester) ⋆ K s (K s a)
def eye := T s s.tester s.tester
def look (x y : A) := T s (x ⋆ s.argument y x) (y ⋆ s.argument y x)

structure PositiveLaws (R : A → A → Prop) : Prop where
 k : ∀ x y, R (K s x ⋆ y) x
 b : ∀ x u v, R (S s ⋆ u ⋆ v ⋆ x) (u ⋆ K s x ⋆ (v ⋆ x))
 diag : ∀ x u, R (T s x x ⋆ u) u
 lens : ∀ x y u, R (look s x y ⋆ (u ⋆ x)) (T s x y ⋆ (u ⋆ y))

def EquivAt (R : A → A → Prop) (t x y : A) :=
 ∀ u, R (t ⋆ (u ⋆ x)) (t ⋆ (u ⋆ y))
def lower (u z : A) := comp s (S s ⋆ K s u) (S s ⋆ S s ⋆ K s (K s z))

variable {s} {R U : A → A → Prop}
variable (c : Congruence s R) (e : PositiveLaws s R)
theorem PositiveLaws.weaken (v : PositiveLaws s R) (i : Below R U) : PositiveLaws s U where
 k _ _ := i (v.k _ _)
 b _ _ _ := i (v.b _ _ _)
 diag _ _ := i (v.diag _ _)
 lens _ _ _ := i (v.lens _ _ _)

include c e
theorem reflected_lens (x y u : A) : R (look s x y ⋆ u) (T s x y ⋆ u) :=
 c.tr (c.ap (c.refl _) (c.sym (e.k u x)))
   (c.tr (e.lens x y (K s u)) (c.ap (c.refl _) (e.k u y)))

theorem tester_respects_arguments (x y : A) : EquivAt s R (T s x y) x y :=
 fun u => c.tr (c.sym (reflected_lens c e x y _)) (e.lens x y u)

theorem witness_reflects {x y : A} (h : R (x ⋆ s.argument y x) (y ⋆ s.argument y x)) : R x y := by
 have test (u : A) : R (T s x y ⋆ u) u :=
   c.tr (c.sym (reflected_lens c e x y _))
      (c.tr (c.ap (c.ap (c.refl _) (c.sym h)) (c.refl _)) (e.diag _ _))
 have g (a : A) := c.tr (test (eye s ⋆ a)) (e.diag s.tester a)
 exact c.tr (c.sym (g x)) (c.tr (tester_respects_arguments c e x y (eye s)) (g y))

theorem constant_congr {x y : A} (h : R x y) : R (K s x) (K s y) :=
 witness_reflects c e (c.tr (e.k _ _) (c.tr h (c.sym (e.k _ _))))

theorem composition_law (a b x : A) : R (comp s a b ⋆ x) (a ⋆ (b ⋆ x)) :=
 c.tr (e.b _ _ _) (c.ap (e.k _ _) (c.refl _))

theorem lowering_law (a u z : A) : R (lower s u z ⋆ a) (K s (u ⋆ (a ⋆ z))) := by
 have g : R (S s ⋆ S s ⋆ K s (K s z) ⋆ a) (S s ⋆ K s a ⋆ K s z) :=
   c.tr (e.b _ _ _) (c.ap (c.refl _) (e.k _ _))
 have fk (p q : A) : R (S s ⋆ K s p ⋆ K s q) (K s (p ⋆ q)) := by
   apply witness_reflects c e
   exact c.tr (composition_law c e _ _ _) (c.tr (c.ap (c.refl _) (e.k _ _)) (c.sym (e.k _ _)))
 exact c.tr (composition_law c e _ _ _) (c.tr (c.ap (c.refl _) (c.tr g (fk _ _))) (fk _ _))

theorem tester_constant_invariance (x y z : A) : R (T s (K s x) (K s y) ⋆ z) (T s x y ⋆ z) :=
 c.tr (c.sym (reflected_lens c e (K s x) (K s y) z))
    (c.ap (c.ap (c.ap (c.refl _) (constant_congr c e (e.k _ _))) (e.k _ _)) (c.refl _))

theorem gate (a x y : A) :
    R (G s a ⋆ K s x ⋆ y) (T s (K s x) (K s y) ⋆ a) := by
 have h : R (G s a ⋆ K s x) (S s ⋆ (s.tester ⋆ K s (K s x)) ⋆ K s a) :=
   c.tr (e.b _ _ _) (c.ap (composition_law c e _ _ _) (e.k _ _))
 exact c.tr (c.ap h (c.refl _)) (c.tr (e.b _ _ _) (c.ap (c.refl _) (e.k _ _)))

def probe (s : Signature A) (x z : A) :=
  s.app (s.app (S s) (s.app (G s (K s z)) (K s (K s x)))) (K s s.tester)

theorem probe_law (x y z : A) : R (probe s x z ⋆ y) (T s x y ⋆ K s z ⋆ s.tester) := by
 have g := c.tr (gate c e (K s z) (K s x) (K s y))
    (c.tr (tester_constant_invariance c e (K s x) (K s y) _) (tester_constant_invariance c e x y _))
 exact c.tr (e.b _ _ _) (c.ap g (e.k _ _))

theorem duplication (x y z : A) : R (T s x y ⋆ z) (T s x y ⋆ (T s x y ⋆ K s z ⋆ s.tester)) := by
 have g := c.tr (probe_law c e x x z)
   (c.tr (c.ap (e.diag _ _) (c.refl _)) (e.k _ _))
 exact c.tr (c.ap (c.refl _) (c.sym g))
   (c.tr (tester_respects_arguments c e x y (probe s x z)) (c.ap (c.refl _) (probe_law c e x y z)))

theorem left {t x y : A} (f : EquivAt s R t x y) (a : A) :
    EquivAt s R t (a ⋆ x) (a ⋆ y) := by
 intro u
 exact c.tr (c.ap (c.refl _) (c.sym (composition_law c e u a x)))
   (c.tr (f (comp s u a)) (c.ap (c.refl _) (composition_law c e u a y)))

theorem right {p q x y : A} (f : EquivAt s R (T s p q) x y) (z : A) :
    EquivAt s R (T s p q) (x ⋆ z) (y ⋆ z) := by
 intro u
 have g (a) := c.ap (c.refl (T s p q)) (lowering_law c e a u z)
 have m := c.tr (c.sym (g x)) (c.tr (f (lower s u z)) (g y))
 exact c.tr (duplication c e p q _) (c.tr (c.ap (c.refl _) (c.ap m (c.refl s.tester))) (c.sym (duplication c e p q _)))

omit e in
theorem contained (t : A) : Below R (EquivAt s R t) :=
 fun _ _ h _ => c.ap (c.refl _) (c.ap (c.refl _) h)

theorem expanded_congruence (p q : A) : Congruence s (EquivAt s R (T s p q)) where
 refl _ _ := c.refl _
 sym := fun _ _ h u => c.sym (h u)
 tr := fun _ _ _ h k u => c.tr (h u) (k u)
 ap := fun _ b a _ h k u => c.tr (right c e h a u) (left c e k b u)

theorem expanded_identifies (p q : A) : EquivAt s R (T s p q) p q :=
  tester_respects_arguments c e p q

theorem split_of_total_expansion (p q : A) (h : ∀ a b, EquivAt s R (T s p q) a b) :
    ∀ a b, Project s R p q a b :=
 fun a b => c.tr (c.ap (c.refl _) (c.sym (e.diag s.tester _)))
   (c.tr (h a b (eye s)) (c.ap (c.refl _) (e.diag _ _)))

end OpenTuring.Calculus.Applicative.Splitting
namespace OpenTuring.Calculus.Applicative.Splitting
variable {A : Type u} {s : Signature A} {R : A → A → Prop}
theorem identity_ne_constant (c : Congruence s R) (e : PositiveLaws s R) (h : Proper R) : ¬R (eye s) (K s (eye s)) := by
 intro p
 have q (x : A) : R x (eye s) :=
    c.tr (c.sym (e.diag s.tester x)) (c.tr (c.ap p (c.refl x)) (e.k _ _))
 exact h (fun a b => c.tr (q a) (c.sym (q b)))
theorem finite_split (c : Congruence s R) (e : PositiveLaws s R) (h : Proper R) (l : List (A × A)) :
  ∃ U, Below R U ∧ Congruence s U ∧ PositiveLaws s U ∧ Proper U ∧ ¬U (eye s) (K s (eye s)) ∧
    ∀ a ∈ l, Split s U a.1 a.2 := by
 induction l generalizing R with
 | nil => exact ⟨R,fun _ _ x => x,c,e,h,identity_ne_constant c e h,by simp⟩
 | cons a l ih =>
   by_cases z : ∀ u v, EquivAt s R (T s a.1 a.2) u v
   · obtain ⟨U,i,d,f,g,m,r⟩ := ih c e h
     exact ⟨U,i,d,f,g,m,by
       intro b hb
       rcases List.mem_cons.mp hb with rfl|hb
       · exact Or.inr (fun _ _ => i (split_of_total_expansion c e _ _ z _ _))
       · exact r _ hb⟩
   · have k := contained c (T s a.1 a.2)
     obtain ⟨U,i,d,f,g,m,r⟩ := ih (expanded_congruence c e _ _) (e.weaken k) z
     exact ⟨U,fun _ _ v => i (k v),d,f,g,m,by
       intro b hb
       rcases List.mem_cons.mp hb with rfl|hb
       · exact Or.inl (i (expanded_identifies c e _ _))
       · exact r _ hb⟩
def close (s : Signature A) (R : A → A → Prop) : List A → A → A → Prop
 | [] => R
 | t::l => EquivAt s (close s R l) t

def wrap (s : Signature A) : List A → List A → A → A
 | t::l,u::v,x => wrap s l v (s.app t (s.app u x))
 | _,_,x => x

theorem close_iff_wrapped (l : List A) (x y : A) :
 close s R l x y ↔ ∀ v : List A, v.length = l.length → R (wrap s l v x) (wrap s l v y) := by
 induction l generalizing x y with
 | nil =>
   constructor
   · exact fun p v _ => by cases v <;> exact p
   · exact fun h => h [] rfl
 | cons t l ih =>
   constructor
   · rintro h (_|⟨u,v⟩) len
     · contradiction
     · exact (ih _ _).mp (h u) v (Nat.succ.inj len)
   · intro h u
     exact (ih _ _).mpr (fun v g => h (u::v) (congrArg Nat.succ g))

end OpenTuring.Calculus.Applicative.Splitting
namespace OpenTuring.Calculus.Applicative.Splitting
variable {A : Type u} {s : Signature A} {R : A → A → Prop}
variable (s)
local infixl:70 " ⋆ " => s.app
def F := comp s (S s ⋆ K s s.tester) (S s)
def W (a b : A) :=
 S s ⋆ (comp s (S s) (comp s (F s) (S s ⋆ K s (G s a)))) ⋆ G s b

variable {s}
local infixl:70 " •ₛ " => s.app
def Total (s : Signature A) : Prop := ∀ x y, Split s Eq x y
variable (e : PositiveLaws s Eq)
include e
theorem extensional {a b : A} (v : ∀ z, s.app a z = s.app b z) : a=b :=
 witness_reflects (s:=s) (R:=Eq) ⟨Eq.refl,fun _ _ => Eq.symm,fun _ _ _ => Eq.trans,
    fun _ _ _ _ h k => by cases h; cases k; rfl⟩ e (v _)
theorem liftK (u v : A) : s.app (s.app (S s) (K s u)) (K s v) = K s (s.app u v) := by
 apply extensional e
 intro z
 rw [e.b,e.k,e.k,e.k]
theorem cl (a b z : A) : s.app (comp s a b) z = s.app a (s.app b z) := by
 unfold comp
 rw [e.b,e.k]
theorem gl (a x y : A) : s.app (s.app (G s a) (K s x)) y = s.app (T s (K s x) (K s y)) a := by
 unfold G T
 rw [e.b,cl e,e.k,e.b,e.k]
theorem evalW (a b x y : A) :
    s.app (s.app (W s a b) (K s x)) y =
     T s (s.app (T s (K s x) (K s y)) a) (s.app (T s (K s x) (K s y)) b) := by
 unfold W
 rw [e.b,cl e,cl e,liftK e,e.b]
 unfold F
 rw [cl e,e.b,e.k,liftK e,gl e,gl e]
 rfl
theorem k_inj {x y : A} (h : K s x=K s y) : x=y := by
 have v := congrArg (s.app · s.tester) h
 rwa [e.k,e.k] at v
theorem weak (sc : Total s) (a b : A) (m : a≠b) :
  (∀ x y, x ≠ y → s.app (s.app (W s a b) (K s x)) y = T s a a) ∧
  (∀ x, s.app (s.app (W s a b) (K s x)) x ≠ T s a a) := by
 constructor
 · intro x y n
   have f := (sc (K s x) (K s y)).resolve_left (fun t => n (k_inj e t))
   rw [evalW e,show s.app (T s (K s x) (K s y)) a = s.app (T s (K s x) (K s y)) b from f a b]
   apply extensional e
   intro z
   rw [e.diag,e.diag]
 · intro x h
   rw [evalW e,e.diag,e.diag] at h
   have f : s.app (T s a b) a = s.app (T s a b) b := (sc a b).resolve_left m a b
   rw [h,e.diag,e.diag] at f
   exact m f
end OpenTuring.Calculus.Applicative.Splitting
