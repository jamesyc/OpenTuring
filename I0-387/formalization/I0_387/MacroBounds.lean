module
public import I0_387.MacroProgram
import all Init.Data.Nat.Control

/-! Relocation needs only allocated labels and the distinguished exit. Show this
once for each emitter, including the reserved header patched by a loop. -/
@[expose] public section
namespace I0_387.MacroProgram
open OpenTuring.RegisterMachine.Observable

def Label (n k : Nat) : Prop := k < n ∨ k = exit

def Targets (n : Nat) : Instr Nat Nat → Prop
  | .halt => True
  | .inc _ j => Label n j
  | .dec _ z p => Label n p ∧ Label n z

private theorem Label.mono {n m k} (h : Label n k) (le : n ≤ m) : Label m k :=
  h.imp_left (fun lt => Nat.lt_of_lt_of_le lt le)

private theorem Targets.mono {n m op} (h : Targets n op) (le : n ≤ m) : Targets m op := by
  cases op with
  | halt => trivial
  | inc => exact Label.mono h le
  | dec => exact ⟨h.1.mono le,h.2.mono le⟩

private structure Extends (s t : Code) : Prop where
  size : s.size ≤ t.size
  old : ∀ i, i < s.size → t[i]? = s[i]?
  rows : ∀ i op, s.size ≤ i → t[i]? = some op → Targets t.size op

private theorem Extends.trans {s t u} (a : Extends s t) (b : Extends t u) : Extends s u := by
  refine ⟨Nat.le_trans a.size b.size,fun i hi =>
    (b.old i (Nat.lt_of_lt_of_le hi a.size)).trans (a.old i hi),?_⟩
  intro i op hi row
  by_cases lt : i < t.size
  · rw [b.old i lt] at row
    exact (a.rows i op hi row).mono b.size
  · exact b.rows i op (Nat.le_of_not_lt lt) row

private def Good (s : Code) (e : Emit) (entry : Bool := true) : Prop :=
  Extends s (e.run s).2 ∧
    ((e.run s).1 < (e.run s).2.size ∨ (entry = false ∧ (e.run s).1 = exit))

private theorem Good.bind {s e a b} {f : Nat → Emit} (h : Good s e a)
    (next : ∀ j t, s.size ≤ t.size → Label t.size j → Good t (f j) b) :
    Good s (e >>= f) b := by
  have n := next _ _ h.1.size (h.2.imp_right And.right)
  exact ⟨h.1.trans n.1,n.2⟩

private theorem node_ok {s : Code} {op} (safe : Targets s.size op) : Good s (node op) := by
  change Extends s (s.push op) ∧ (s.size < (s.push op).size ∨ _)
  refine ⟨⟨by simp,?_,?_⟩,Or.inl (by simp)⟩
  · intro i hi; simp [Array.getElem?_push,Nat.ne_of_lt hi]
  · intro i v hi row
    rw [Array.getElem?_push] at row
    split at row
    · cases row; exact safe.mono (by simp)
    · obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp row
      omega

private theorem inc_ok {s : Code} {r k} (h : Label s.size k) : Good s (inc r k) :=
  node_ok (op := .inc r k) h

private theorem dec_ok {s : Code} {r p z} (a : Label s.size p) (b : Label s.size z) :
    Good s (dec r p z) := node_ok (op := .dec r z p) ⟨a,b⟩

private theorem patch {s t : Code} {op} (tail : Extends (s.push .halt) t)
    (safe : Targets t.size op) : Extends s (t.set! s.size op) ∧ s.size < (t.set! s.size op).size := by
  have lt : s.size < t.size := by simpa [Nat.lt_iff_add_one_le] using tail.size
  simp only [Array.set!_eq_setIfInBounds,Array.size_setIfInBounds]
  refine ⟨⟨by simp [Nat.le_of_lt lt],?_,?_⟩,lt⟩
  · intro i hi
    rw [Array.getElem?_setIfInBounds,ite_eq_right (Nat.ne_of_gt hi),tail.old i (by simp;omega)]
    simp [Array.getElem?_push,Nat.ne_of_lt hi]
  · intro i v hi row
    simp only [Array.size_setIfInBounds]
    rw [Array.getElem?_setIfInBounds] at row
    by_cases eq : s.size = i
    · subst i; simp [lt]  at row; subst v; exact safe
    · exact tail.rows i v (by simp;omega) (by simpa [eq] using row)

private theorem loop_ok {s : Code} {r k a} {body : Nat → Emit} (h : Label s.size k)
    (ok : Good (s.push .halt) (body s.size) a) : Good s (loop r k body) := by
  have le := Nat.le_trans (show s.size ≤ (s.push .halt).size by simp) ok.1.size
  have patched := patch (op := .dec r k _) ok.1 ⟨ok.2.imp_right And.right,h.mono le⟩
  exact ⟨patched.1,Or.inl patched.2⟩

private theorem transfer_ok {s : Code} {r k b} (h : Label s.size k) : Good s (transfer r b k) :=
  loop_ok (body := inc b) h (inc_ok (Or.inl (by simp)))

private theorem duplicate_ok {s : Code} {r b c k} (h : Label s.size k) :
    Good s (duplicate r b c k) := by
  unfold duplicate
  apply loop_ok (a := true) h
  exact Good.bind (inc_ok (Or.inl (by simp))) (fun _ _ _ j => inc_ok j)

private theorem pairing_ok {s : Code} {a b out k} (h : Label s.size k) :
    Good s (pairing a b out k) := by
  let t := s.push (.halt : Instr Nat Nat)
  let left : Emit := do dec a (← transfer a b (← inc out s.size)) k
  let right : Emit := do inc a (← inc out s.size)
  have header : s.size < t.size := by simp [t]
  have d : Good t left := by
    unfold left
    refine Good.bind (inc_ok (Or.inl header)) ?_
    intro j u le hj
    refine Good.bind (transfer_ok hj) ?_
    intro l _ le' hl
    exact dec_ok hl (h.mono (by omega))
  have c : Good (left.run t).2 right := by
    unfold right
    refine Good.bind (inc_ok (Or.inl (Nat.lt_of_lt_of_le header d.1.size))) ?_
    exact fun _ _ _ j => inc_ok j
  have patched := patch (op := .dec b (left.run t).1 (right.run (left.run t).2).1)
    (d.1.trans c.1) ⟨c.2.imp_right And.right,Label.mono (d.2.imp_right And.right) c.1.size⟩
  exact ⟨patched.1,Or.inl patched.2⟩

private theorem push_ok {s : Code} {k} (h : Label s.size k) : Good s (push k) := by
  unfold push
  refine Good.bind (transfer_ok h) ?_
  intro _ _ _ hj
  exact Good.bind (pairing_ok hj) (fun _ _ _ hl => transfer_ok hl)

private theorem split_ok {s : Code} {k} (h : Label s.size k) : Good s (split k) := by
  unfold split
  apply loop_ok (a := true) h
  have header : s.size < (s.push .halt).size := by simp
  refine Good.bind (transfer_ok (Or.inl header)) ?_
  intro j _ le hj
  exact Good.bind (dec_ok (Or.inl (Nat.lt_of_lt_of_le header le)) hj) (fun _ _ _ hl => inc_ok hl)

private theorem increments_ok {s : Code} {r k n} (h : Label s.size k) :
    Good s (increments r n k) false := by
  suffices ∀ i (hi : i ≤ n) (s : Code) k, Label s.size k →
      Good s (Nat.foldM.loop n (fun _ _ j => inc r j) i hi k) false from
    this n (by omega) s k h
  intro i
  induction i with
  | zero =>
    intro _ t j hj
    rw [Nat.foldM.loop]
    exact ⟨⟨Nat.le_refl _,fun _ _ => rfl,fun _ _ ge row =>
      absurd (Array.getElem?_eq_some_iff.mp row).choose (Nat.not_lt_of_le ge)⟩,
      hj.imp_right (fun e => ⟨rfl,e⟩)⟩
  | succ i ih =>
    intro hi t j hj
    rw [Nat.foldM.loop]
    exact Good.bind (inc_ok hj) (fun l u _ hl => ih _ u l hl)

private theorem combine_ok {s : Code} {k} (h : Label s.size k) : Good s (combine k) := by
  unfold combine
  refine Good.bind (loop_ok h (increments_ok (Or.inl (by simp)))) ?_
  intro _ _ _ hj
  refine Good.bind (pairing_ok hj) ?_
  intro _ _ _ hl
  exact Good.bind (transfer_ok hl) (fun _ _ _ hm => split_ok hm)

set_option maxHeartbeats 750000 in
private theorem emit_ok {c fn} (e : emit c = some fn) : Good #[] fn := by
  have stop : Label (#[] : Code).size exit := Or.inr rfl
  have clear (r : Nat) : Good #[] (loop r exit pure) := by
    apply loop_ok (a := true) stop
    exact ⟨⟨Nat.le_refl _,fun _ _ => rfl,fun _ _ ge row =>
      absurd (Array.getElem?_eq_some_iff.mp row).choose (Nat.not_lt_of_le ge)⟩,
      Or.inl (show 0 < 1 by decide)⟩
  have copy (r : Nat) : Good #[] (do push (← duplicate r 6 1 (← transfer 6 r exit))) := by
    refine Good.bind (transfer_ok stop) ?_
    intro _ _ _ hj
    exact Good.bind (duplicate_ok hj) (fun _ _ _ hl => push_ok hl)
  have tag (n : Nat) : Good #[] (do combine (← increments 1 n exit)) :=
    Good.bind (increments_ok stop) (fun _ _ _ hl => combine_ok hl)
  unfold emit at e
  split at e
  case h_1 | h_2 | h_3 => rw [← Option.some.inj e]; exact inc_ok stop
  case h_4 | h_5 | h_6 => rw [← Option.some.inj e]; exact clear _
  case h_7 | h_8 | h_9 => rw [← Option.some.inj e]; exact copy _
  case h_10 | h_11 | h_12 | h_13 => rw [← Option.some.inj e]; exact tag _
  case h_14 =>
    split at e
    · rw [← Option.some.inj e]; exact Good.bind (increments_ok stop) (fun _ _ _ hl => push_ok hl)
    · contradiction

theorem compiled_bounds {c entry rows} (h : compile c = some (entry,rows)) :
    entry < rows.size ∧ rows.size ≤ exit ∧
    ∀ (i : Nat) op, rows[i]? = some op → Targets rows.size op := by
  cases e : emit c with
  | none => simp [compile,e] at h
  | some fn =>
    have ok := emit_ok e
    unfold Good at ok
    cases run : fn.run #[] with
    | mk j t =>
      by_cases lim : t.size ≤ exit <;> simp [compile,e,run,guard,lim] at h
      · obtain ⟨rfl,rfl⟩ := h
        rw [run] at ok
        exact ⟨ok.2.resolve_right (by simp),lim,fun i op => ok.1.rows i op (Nat.zero_le i)⟩
      · contradiction

theorem Label.lt_64 {n k} (h : Label n k) (size : n ≤ exit) : k < 64 := by
  unfold Label exit at *
  omega

end I0_387.MacroProgram
