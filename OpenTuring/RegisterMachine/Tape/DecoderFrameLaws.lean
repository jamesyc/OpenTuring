module
public import OpenTuring.RegisterMachine.Tape.DecoderFrame
public import OpenTuring.Machine.Tape.SymbolicWords

/-! Local word equations suffice for every frame update, including nonstandard blocks. -/
@[expose] public section
namespace OpenTuring.RegisterMachine.DecoderFrame
open OpenTuring.Machine.Tape OpenTuring.Machine.Packed

structure FrameReading (M : Type) (C : Type) [Zero M] [OfNat M 1] [Add M] where
  read : WordConfig → (Nat → M) → C
  after : (Nat → M) → List Atom → M → M
  push : Bool → M → M
  marks : M → M → M
  pose : Nat → Bool → M → M → C
  read_eq : ∀ c v, read c v = pose c.q c.right (after v c.rear 0) (after v c.front 0)
  nil : ∀ v t, after v [] t = t
  bit : ∀ v b xs t, after v (.bit b :: xs) t = push b (after v xs t)
  rep : ∀ v i xs t, after v (.rep i :: xs) t = marks (v i) (after v xs t)
  zero : ∀ t, marks 0 t = t
  succ : ∀ n t, marks (n + 1) t = push true (marks n t)

namespace FrameReading
variable {M C : Type} [Zero M] [OfNat M 1] [Add M] (W : FrameReading M C)

theorem append (a b : List Atom) (v : Nat → M) (t : M) :
    W.after v (a ++ b) t = W.after v a (W.after v b t) := by
  induction a with
  | nil => simp only [List.nil_append, W.nil]
  | cons x xs ih => cases x <;> simp only [List.cons_append, W.bit, W.rep, ih]

private theorem bits (xs : List Bool) (v w : Nat → M) (t : M) :
    W.after v (xs.map Atom.bit) t = W.after w (xs.map Atom.bit) t := by
  induction xs with
  | nil => simp [W.nil]
  | cons x xs ih => simp only [List.map_cons, W.bit, ih]

private theorem padding (n : Nat) (v w : Nat → M) (t : M) :
    W.after v (List.replicate n (.bit true)) t = W.after w (List.replicate n (.bit true)) t := by
  induction n with
  | zero => simp [W.nil]
  | succ n ih => simp only [List.replicate_succ, W.bit, ih]

private theorem file_eq {count : Nat} (rs ts : Registers) (v w : Nat → M)
    (ok : ∀ i, i < count → ∀ tail, W.after v (rs i) tail = W.after w (ts i) tail)
    (is : List Nat) (bound : ∀ i ∈ is, i < count) (last : M) :
    W.after v (is.flatMap fun i => [.bit false,.bit true] ++ rs i) last =
    W.after w (is.flatMap fun i => [.bit false,.bit true] ++ ts i) last := by
  induction is with
  | nil => simp [W.nil]
  | cons i is ih =>
    simp only [List.flatMap_cons, W.append, W.bit, W.nil]
    rw [ih (fun j hj => bound j (List.mem_cons_of_mem _ hj)), ok i (bound i (List.mem_cons_self ..))]

private theorem frame_eq (layout : UnaryLayout) (pc : List Bool) (p k : Nat) (rs ts : Registers)
    (v w : Nat → M)
    (gap : ∀ t, W.after w (List.replicate (p - pc.length) (.bit true)) (W.marks (v layout.count) t) =
      W.after w (List.replicate (k - pc.length) (.bit true)) (W.marks (w layout.count) t))
    (regs : ∀ i, i < layout.count →
      ∀ tail, W.after v (rs i) tail = W.after w (ts i) tail) :
    W.read (layout.frameAtLeast pc p rs) v = W.read (layout.frameAtLeast pc k ts) w := by
  have eqfile := W.file_eq rs ts v w regs layout.registers
    (fun _ member => layout.mem_registers member)
  simp only [W.read_eq, UnaryLayout.frameAtLeast, UnaryLayout.schema, Schema.assemble,
    List.append_nil, List.nil_append, W.append, W.rep, W.bit, W.nil, List.reduceReplicate,
    W.bits _ v w, W.padding _ v w, eqfile, gap]

theorem empty (layout : UnaryLayout) (pc : List Bool) (width r : Nat) (hr : r < layout.count)
    (rs : Nat → M) (e : M) (zero : rs r = 0) :
    W.read (layout.frameAtLeast pc width (OpenTuring.Store.set «variables» r [])) (layout.values rs e) =
      W.read (layout.frameAtLeast pc width «variables») (layout.values rs e) := by
  apply W.frame_eq layout _ _ _ _ _ _ _ (fun _ => rfl)
  intro i bound tail
  by_cases eq : i = r <;>
    simp [OpenTuring.Store.set, «variables», W.rep, W.nil, W.zero, UnaryLayout.values, eq, Nat.ne_of_lt hr, zero]

theorem marked (layout : UnaryLayout) (pc : List Bool) (width r : Nat) (hr : r < layout.count)
    (rs ts : Nat → M) (e : M) (added : rs r + 1 = ts r)
    (other : ∀ i, i ≠ r → rs i = ts i) :
    W.read (layout.frameAtLeast pc width (OpenTuring.Store.set «variables» r [.bit true,.rep r])) (layout.values rs e) =
      W.read (layout.frameAtLeast pc width «variables») (layout.values ts e) := by
  apply W.frame_eq layout
  · simp [UnaryLayout.values]
  · intro i bound tail
    by_cases eq : i = r
    · subst i
      simp [OpenTuring.Store.set, «variables», UnaryLayout.values, Nat.ne_of_lt hr, W.bit, W.rep, W.nil, ← W.succ, added]
    · simp [OpenTuring.Store.set, «variables», UnaryLayout.values, Nat.ne_of_lt bound, W.rep, W.nil, eq, other i eq]

theorem grow (layout : UnaryLayout) (pc : List Bool) (width : Nat) (len : pc.length ≤ width)
    (rs : Nat → M) (e : M) :
    W.read (layout.frameAtLeast pc (width+1) «variables») (layout.values rs e) =
      W.read (layout.frameAtLeast pc width «variables») (layout.values rs (e+1)) := by
  apply W.frame_eq layout
  · simp only [UnaryLayout.values, ↓reduceIte]
    intro tail
    rw [show width+1-pc.length = (width-pc.length)+1 from by omega,
      List.replicate_succ', W.append, W.bit, W.nil, W.succ]
  · intro i bound tail
    simp [«variables», W.rep, W.nil, UnaryLayout.values, Nat.ne_of_lt bound]

theorem increment (layout : UnaryLayout) (pc : List Bool) (width : Nat) (len : pc.length ≤ width)
    (r : Nat) (hr : r < layout.count) (rs : Nat → M) (e : M) :
    W.read (layout.frameAtLeast pc (width+1) (OpenTuring.Store.set «variables» r [.bit true,.rep r])) (layout.values rs e) =
      W.read (layout.frameAtLeast pc width «variables») (layout.values (Store.set rs r (rs r+1)) (e+1)) := by
  exact (W.marked layout pc _ r hr rs _ e (by simp [Store.set])
    (fun i different => by simp [Store.set, different])).trans (W.grow layout pc width len _ e)

theorem decrement_source (layout : UnaryLayout) (pc : List Bool) (width r : Nat)
    (hr : r < layout.count) (rs : Nat → M) (e previous : M) (added : previous + 1 = rs r) :
    W.read (layout.frameAtLeast pc width (OpenTuring.Store.set «variables» r [.bit true,.rep r]))
        (layout.values (Store.set rs r previous) e) =
      W.read (layout.frameAtLeast pc width «variables») (layout.values rs e) := by
  apply W.marked layout pc width r hr _ rs e
  · simpa only [Store.set, ↓reduceIte] using added
  · intro i different
    simp [Store.set, different]

def native : FrameReading Nat Configuration where
  read := WordConfig.decode
  after := packAfter
  push b t := 2 * t + b.toNat
  marks := ones
  pose := facing
  read_eq c v := by simp only [WordConfig.decode, packAfter_zero]
  nil _ _ := rfl
  bit _ _ _ _ := rfl
  rep _ _ _ _ := rfl
  zero _ := rfl
  succ _ _ := rfl

end FrameReading
end OpenTuring.RegisterMachine.DecoderFrame
