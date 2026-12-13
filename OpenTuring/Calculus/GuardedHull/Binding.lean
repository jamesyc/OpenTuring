module
public import OpenTuring.Calculus.GuardedHull.Comparison

@[expose] public section
namespace OpenTuring.Calculus.GuardedHull.World
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔] {P : V → Prop} {R : Rules P}
noncomputable section
variable {w v : World R} {i j k x y z a b c d : V}

variable {p q r t : V}

/-- Independence of an active coordinate, relative to a fixed mark. -/
def Fixed (R : Rules P) (j k i p : V) : Prop :=
  ∀ ⦃w v : World R⦄, w.Inc j k → w.Step i v → w.holds i → (w.holds p ↔ v.holds p)

/-- Agreement of a formula and its variant in which free x is represented by d. -/
def Variant (R : Rules P) (j k x d p q : V) : Prop :=
  ∀ ⦃w : World R⦄, w.Inc j k → w.Mirrors j k x d → (w.holds p ↔ w.holds q)

theorem Variant.all (h : Variant R j k x d p q) (gi : Good R i)
    (ix : i ≠ x) (id : i ≠ d) (ij : i ≠ j) (ik : i ≠ k) :
    Variant R j k x d (cQ i p) (cQ i q) := by
  intro w m e
  rw [box,box]
  exact forall_congr' fun v => forall_congr' fun s =>
    h (s.keep (gi w) m ij ik).2 (e.step s gi ix id ij ik)

/-- The two-step path can be replayed with a fresh proxy for x.
At the failing end, activity of the proxy records the return path.
At the other end, truth of q itself guarantees activity. -/
theorem shift (m : w.Inc j k) (s : w.Step i v) (wi : w.holds i)
    (gx : Good R x) (xj : x ≠ j) (xk : x ≠ k) (ij : i ≠ j) (ik : i ≠ k)
    (hp : w.holds (cQ x p)) (pq : ∀ u : World R, u.Inc j k → u.holds p → u.holds q)
    (bound : V)
    (rename : ∀ d, bound < d → d ≠ j → d ≠ k → d ≠ x → d ≠ i →
      ∃ r t, Fixed R j k d q ∧ Variant R j k x d p r ∧ Variant R j k x d q t ∧
        Fixed R j k x r ∧ Fixed R j k x t ∧
        ∀ ⦃o u : World R⦄, o.Inc j k → o.Step i u → o.holds i → o.holds r → u.holds t) :
    v.holds (cQ x q) := by
  by_contra bad
  obtain ⟨u,l,uq⟩ := not_box.mp bad
  obtain ⟨vi,mv⟩ := s.keep wi m ij ik
  have mu := (l.keep (gx v) mv xj xk).2
  let back := dia x (both i (dia i (cQ x p)))
  have ret : u.holds back :=
    diamond.mpr ⟨v,l.symm,and_iff.mpr ⟨vi,diamond.mpr ⟨w,s.symm,hp⟩⟩⟩
  obtain ⟨d,lt,ed⟩ := pad R (cI (notCode q) back) [bound,j,k,x,i].sum
  have far : ∀ {t}, t ∈ [bound,j,k,x,i] → t < d :=
    fun {_} h => lt_of_le_of_lt (List.single_le_sum (fun _ _ => by simp) _ h) lt
  have dj : d ≠ j := (far (by simp)).ne'
  have dk : d ≠ k := (far (by simp)).ne'
  obtain ⟨r,t,fq,pr,qt,fr,ft,rt⟩ := rename d (far (by simp)) dj dk
    (far (by simp)).ne' (far (by simp)).ne'
  have ud := (ed u).mpr (u.imp.mpr fun _ => ret)
  obtain ⟨z,uz,ez⟩ := mu.copy x d
  obtain ⟨zd,mz⟩ := uz.keep ud mu dj dk
  have zq := mt (fq mu uz ud).mpr uq
  have zt := mt (qt mz (ez.mirrors (gx z) xj xk)).mpr zq
  obtain ⟨a,za,ha⟩ := diamond.mp (z.imp.mp ((ed z).mp zd) (neg.mpr zq))
  have ma := (za.keep (gx z) mz xj xk).2
  obtain ⟨ai,ah⟩ := and_iff.mp ha
  obtain ⟨b,ab,bh⟩ := diamond.mp ah
  obtain ⟨bi,mb⟩ := ab.keep ai ma ij ik
  obtain ⟨c,bc,ec⟩ := mb.copy d x
  have mc := (bc.keep (gx b) mb xj xk).2
  have cp := bc bh
  have cd := (ed c).mpr (c.imp.mpr fun hn => (neg.mp hn (pq c mc cp)).elim)
  have cr := (pr mc (ec.mirrors cd dj dk).symm).mp cp
  have br := (fr mb bc (gx b)).mpr cr
  exact zt ((ft mz za (gx z)).mpr (rt mb ab.symm bi br))

/-- Independence under a binder requires fresh variants of its body,
with the original binder absent and the unused coordinate still unused. -/
theorem fixed_all (gx : Good R x) (xj : x ≠ j) (xk : x ≠ k) (ij : i ≠ j) (ik : i ≠ k)
    (bound : V)
    (rename : ∀ d, bound < d → d ≠ j → d ≠ k → d ≠ x → d ≠ i →
      ∃ r, Fixed R j k d p ∧ Variant R j k x d p r ∧ Fixed R j k x r ∧ Fixed R j k i r) :
    Fixed R j k i (cQ x p) := by
  have forward ⦃w v : World R⦄ (m : w.Inc j k) (s : w.Step i v) (wi : w.holds i)
      (hp : w.holds (cQ x p)) : v.holds (cQ x p) := by
    refine shift m s wi gx xj xk ij ik hp (fun _ _ => id) bound ?_
    intro d lt dj dk dx di
    obtain ⟨r,f,e,fx,fi⟩ := rename d lt dj dk dx di
    exact ⟨r,r,f,e,e,fx,fx,fun _ _ mo l oi => (fi mo l oi).mp⟩
  intro w v m s wi
  obtain ⟨vi,mv⟩ := s.keep wi m ij ik
  exact ⟨forward m s wi,forward mv s.symm vi⟩

/-- Permute quantifiers using independence of the renamed body and
of that body under the inner binder. -/
theorem commute (m : w.Inc j k) (gx : Good R x) (gi : Good R i)
    (xj : x ≠ j) (xk : x ≠ k) (ij : i ≠ j) (ik : i ≠ k) (ix : i ≠ x)
    (bound : V)
    (rename : ∀ d, bound < d → d ≠ j → d ≠ k → d ≠ x → d ≠ i →
      ∃ r, Fixed R j k d p ∧ Variant R j k x d p r ∧ Fixed R j k x r ∧
        Fixed R j k x (cQ i r))
    (hp : w.holds (cQ x (cQ i p))) : w.holds (cQ i (cQ x p)) := by
  refine box.mpr fun v s => shift m s (gi w) gx xj xk ij ik hp
    (fun u mu h => local_box h (gi u) mu ij ik) bound ?_
  intro d lt dj dk dx di
  obtain ⟨r,f,e,fx,fi⟩ := rename d lt dj dk dx di
  exact ⟨cQ i r,r,f,e.all gi ix di.symm ij ik,e,fi,fx,fun _ _ _ l _ h => l h⟩

end
end OpenTuring.Calculus.GuardedHull.World
