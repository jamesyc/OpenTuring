module
public import OpenTuring.Search.Coverage.FixedConsumption
public import OpenTuring.Search.StackTrials

@[expose] public section
namespace OpenTuring.Search.Coverage.Stack
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.ArithmeticModel OpenTuring.Internal
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

open OpenTuring.Search.StackTrials
variable (stops : V → V → V → V → V → Prop)

def Avoids (k n p : V) : Prop :=
  ∃ w t d h, Shape k n w h ∧ ¬ stops w t p d h

/-- Each AX leaves at least one stack entry above the saved top.
Guard choices only affect a bounded prefix. -/
def Grows (w p : V) : Prop :=
  ∃ (xs : List V) (u t d h : V), ¬ stops (xs.foldr cantor (cantor u w)) t p d h

/-- The three block simulations for arbitrary PA registers.
These statements track only control, stack and input, without assuming
that every trial is visited or that there is a refutation. -/
structure Blocks (stops : V → V → V → V → V → Prop) : Prop where
  restart : ∀ (t p d k : V), 2 ≤ k → ¬ stops 0 t p d k →
    Grows stops (cantor (k+1) 0) (FixedConsumption.dropFour (p+k))
  emit : ∀ w t p d h : V, w ≠ 0 → 2 ≤ cantorLeft p →
    ¬ stops w t p d h → Grows stops w (FixedConsumption.dropFour p)
  consume : ∀ w t p d h : V, w ≠ 0 → cantorLeft p < 2 →
    ¬ stops w t p d h →
    ∃ q t' d', q ≤ cantorRight p ∧ ¬ stops (cantorRight w) t' q d' (cantorLeft w)

private theorem extend {k n w h p : V} (pos : 0 < n) (s : Shape k n w h) (g : Grows stops w p) :
    ∃ m, n < m ∧ Avoids stops k m p := by
  obtain ⟨xs,u,t,d,h',run⟩ := g
  obtain ⟨m,le,sh⟩ := push_many (by simp) (push pos s u h') xs
  exact ⟨m,succ_le_iff_lt.mp le,_,_,_,_,sh,run⟩

set_option maxHeartbeats 500000 in
theorem laws (blocks : Blocks stops)
    (start : Avoids stops 2 0 0) :
    FixedConsumption.Laws (Avoids stops) where
  initial := start
  restart k p hk avoid := by
    obtain ⟨w,t,d,h,shape,live⟩ := avoid
    rcases shape with ⟨_,rfl,eq⟩ | ⟨l,a,b,bad,_⟩
    · subst h
      obtain ⟨m,lt,r⟩ := extend stops (by simp) (bottom (k+1) 0) (blocks.restart t p d k hk live)
      exact ⟨m,by simpa only [one_add_one_eq_two] using succ_le_iff_lt.mpr lt,r⟩
    · simp at bad
  step k n p hk hn avoid := by
    obtain ⟨w,t,d,h,shape,live⟩ := avoid
    have hw := nonempty shape hk hn
    rcases lt_or_ge (cantorLeft p) 2 with cmd | cmd
    · obtain ⟨q,t',d',le,live'⟩ := blocks.consume _ _ _ _ _ hw cmd live
      obtain ⟨m,rfl⟩ := eq_succ_of_pos hn
      exact ⟨m,q,⟨_,_,_,_,pop shape,live'⟩,.inl ⟨rfl,cmd,le⟩⟩
    · obtain ⟨m,lt,r⟩ := extend stops hn shape (blocks.emit _ _ _ _ _ hw cmd live)
      exact ⟨m,_,r,.inr ⟨lt,cmd,rfl⟩⟩

/-- A word forces a halt in all dispatch contexts with enough stack. -/
def Wins (x : V) : Prop :=
  ∀ k n w t d h, 2 ≤ k → x+2 ≤ n → Shape k n w h →
    stops w t x d h

theorem halt (blocks : Blocks stops) (df : ℒₒᵣ-relation₃ (Avoids stops))
    {x : V} (wins : Wins stops x) (start : Avoids stops 2 0 0) : False := by
  obtain ⟨k,n,hk,hn,w,t,d,h,shape,live⟩ :=
    FixedConsumption.coverage (laws stops blocks start) (.inr df) x
  exact live (wins k n w t d h hk hn shape)

end OpenTuring.Search.Coverage.Stack
