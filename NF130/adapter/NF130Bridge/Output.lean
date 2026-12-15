module
public import OpenTuring.Theory.NF.Semantics
public import ConNF.NF.Hailperin

/-! Transfer the external term model's typed-list comprehension to OpenTuring's
integer-stratified membership language. No theory axiom is added. -/
@[expose] public section
namespace NF130Bridge
open OpenTuring.Logic.Membership
open OpenTuring.Theory.NF (StratifiedAt SetModel)
open ConNF.NF (Fm Sat Strat IsNF)

private def takeList (f : Nat → A) (n : Nat) : List A := List.ofFn fun i : Fin n => f i

@[simp] private theorem prefix_length (f : Nat → A) (n : Nat) : (takeList f n).length = n := by
  simp [takeList]

private theorem prefix_at (f : Nat → A) {n i : Nat} (hi : i < n) :
    (takeList f n)[i]? = some (f i) := by
  simp [takeList, hi]

private theorem prefix_push (f : Nat → A) (a : A) (n : Nat) :
    takeList (pushValue f a) (n + 1) = a :: takeList f n := by
  simp [takeList, List.ofFn_succ, pushValue]

private theorem emit {V : Type} (E : V → V → Prop) (p : Formula) {types : Nat → Int} {n : Nat}
    (hn : 0 < n) (hb : Bound p n) (ht : StratifiedAt types p) :
    ∃ floor : Int, ∀ k : Int, floor ≤ k →
      ∃ q : Fm, Strat (takeList (fun i => (types i + k).toNat) n) q ∧
        ∀ env : Nat → V, Sat E q (takeList env n) ↔ eval E p env := by
  classical
  induction p generalizing n types with
  | bot =>
    refine ⟨0, fun k _ => ⟨.neg (.eq 0 0), ?_, ?_⟩⟩
    · exact ⟨_, prefix_at _ hn, prefix_at _ hn⟩
    · intro env
      simp [Sat, eval, prefix_at env hn]
  | mem i j =>
    obtain ⟨hi,hj⟩ := hb
    change types i + 1 = types j at ht
    refine ⟨-(types i), fun k hk => ⟨.mem i j, ?_, ?_⟩⟩
    · refine ⟨(types i + k).toNat, prefix_at _ hi, ?_⟩
      rw [prefix_at _ hj]
      have hi' : 0 ≤ types i + k := by omega
      apply congrArg some
      omega
    · intro env
      simp [Sat, eval, prefix_at env hi, prefix_at env hj]
  | eq i j =>
    obtain ⟨hi,hj⟩ := hb
    change types i = types j at ht
    refine ⟨0, fun k _ => ⟨.eq i j, ⟨(types i + k).toNat, prefix_at _ hi, ?_⟩, ?_⟩⟩
    · rw [prefix_at _ hj, ht]
    · intro env
      simp [Sat, eval, prefix_at env hi, prefix_at env hj]
      exact ⟨Eq.symm, Eq.symm⟩
  | and p r ip ir =>
    obtain ⟨a,ha⟩ := ip hn hb.1 ht.1
    obtain ⟨b,hb'⟩ := ir hn hb.2 ht.2
    refine ⟨max a b, fun k hk => ?_⟩
    obtain ⟨u,hu,eu⟩ := ha k ((le_max_left _ _).trans hk)
    obtain ⟨v,hv,ev⟩ := hb' k ((le_max_right _ _).trans hk)
    exact ⟨.and u v, ⟨hu,hv⟩, fun env => and_congr (eu env) (ev env)⟩
  | or p r ip ir =>
    obtain ⟨a,ha⟩ := ip hn hb.1 ht.1
    obtain ⟨b,hb'⟩ := ir hn hb.2 ht.2
    refine ⟨max a b, fun k hk => ?_⟩
    obtain ⟨u,hu,eu⟩ := ha k ((le_max_left _ _).trans hk)
    obtain ⟨v,hv,ev⟩ := hb' k ((le_max_right _ _).trans hk)
    refine ⟨.neg (.and (.neg u) (.neg v)), ⟨hu,hv⟩, fun env => ?_⟩
    simp only [Sat, eval, eu env, ev env]
    tauto
  | imp p r ip ir =>
    obtain ⟨a,ha⟩ := ip hn hb.1 ht.1
    obtain ⟨b,hb'⟩ := ir hn hb.2 ht.2
    refine ⟨max a b, fun k hk => ?_⟩
    obtain ⟨u,hu,eu⟩ := ha k ((le_max_left _ _).trans hk)
    obtain ⟨v,hv,ev⟩ := hb' k ((le_max_right _ _).trans hk)
    refine ⟨.neg (.and u (.neg v)), ⟨hu,hv⟩, fun env => ?_⟩
    simp only [Sat, eval, eu env, ev env]
    tauto
  | all p ip =>
    obtain ⟨t,ht⟩ := ht
    obtain ⟨a,ha⟩ := ip (Nat.zero_lt_succ n) hb ht
    refine ⟨a, fun k hk => ?_⟩
    obtain ⟨u,hu,eu⟩ := ha k hk
    have labels : (fun i => (pushValue types t i + k).toNat) =
        pushValue (fun i => (types i + k).toNat) (t + k).toNat := by
      funext i; cases i <;> rfl
    rw [labels, prefix_push] at hu
    exact ⟨.all (t + k).toNat u, hu, fun env => forall_congr' fun x => by
      simpa only [prefix_push] using eu (pushValue env x)⟩
  | ex p ip =>
    obtain ⟨t,ht⟩ := ht
    obtain ⟨a,ha⟩ := ip (Nat.zero_lt_succ n) hb ht
    refine ⟨a, fun k hk => ?_⟩
    obtain ⟨u,hu,eu⟩ := ha k hk
    have labels : (fun i => (pushValue types t i + k).toNat) =
        pushValue (fun i => (types i + k).toNat) (t + k).toNat := by
      funext i; cases i <;> rfl
    rw [labels, prefix_push] at hu
    refine ⟨.neg (.all (t + k).toNat (.neg u)), hu, fun env => ?_⟩
    simp only [Sat, eval]
    have agree : ∀ x, Sat E u (x :: takeList env n) ↔ eval E p (pushValue env x) :=
      fun x => by simpa only [prefix_push] using eu (pushValue env x)
    simp only [agree]
    exact not_forall_not

theorem of_conNF {V : Type} [Nonempty V] {E : V → V → Prop}
    (h : IsNF V E) : SetModel E := by
  refine ⟨inferInstance, h.ext, ?_⟩
  intro p hp env
  obtain ⟨types, ht⟩ := hp
  obtain ⟨m, hm⟩ := formula_bounded p
  obtain ⟨k, hk⟩ := emit E p (Nat.zero_lt_succ m) (hm.mono (Nat.le_succ _)) ht
  obtain ⟨q,typed,agree⟩ := hk k le_rfl
  let tag := fun i => (types i + k).toNat
  have labels : tag = pushValue (fun i => tag (i+1)) (tag 0) := by
    funext i; cases i <;> rfl
  rw [show (fun i => (types i + k).toNat) = tag from rfl, labels, prefix_push] at typed
  obtain ⟨y,hy⟩ := h.comprehension (tag 0) (takeList (fun i => tag (i+1)) m) q typed
    (takeList env m) (by simp)
  exact ⟨y, fun x => (hy x).trans (by simpa only [prefix_push] using agree (pushValue env x))⟩

end NF130Bridge
