module
public import I0_387.Arithmetic.Compose
public import I0_387.Arithmetic.Bounds


/-! Pure source returns may give different addresses for the same next
observable command. Matching observations leaves the finite arithmetic
invariant unchanged and preserves the exact register targets. -/
@[expose] public section
namespace I0_387Native.Program
open OpenTuring.RegisterMachine.Observable (Program Instr successors)
open I0_387Native.Physical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def Seen (p : Program Nat Nat) (nodes : List (Nat × Nat)) (start : V) (a : Nat) (s : Store V) : Prop :=
  ∃ b, p b = p a ∧ At nodes start b s

theorem At.seen {p nodes start a s} (here : At nodes start a (s : Store V)) : Seen p nodes start a s :=
  ⟨a,rfl,here⟩

theorem Seen.congr {p nodes start a b s} (same : p a = p b)
    (here : Seen p nodes start a (s : Store V)) : Seen p nodes start b s := by
  obtain ⟨c,eq,run⟩ := here
  exact ⟨c,eq.trans same,run⟩

private def aliases (p : Program Nat Nat) (nodes : List (Nat × Nat)) (a : Nat) :=
  (nodes.filter fun n => p n.1 == p a).map fun n => (0,n.2)

private theorem seen_iff {p nodes start a s} :
    Seen p nodes start a (s : Store V) ↔ At (aliases p nodes a) start 0 s := by
  simp only [Seen,At,aliases,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨b,eq,c,inside,run⟩
    exact ⟨c,⟨(b,c),⟨inside,eq⟩,rfl⟩,run⟩
  · rintro ⟨c,⟨⟨b,d⟩,⟨inside,eq⟩,same⟩,run⟩
    have : d = c := congrArg Prod.snd same
    subst c
    exact ⟨b,eq,d,inside,run⟩

theorem seen_defined (p : Program Nat Nat) (nodes : List (Nat × Nat)) (start : V) (a : Nat)
    (regs : V → Store V) (graphs : ∀ i, 𝚺ᴬ₁-Function₁[V] (fun n => regs n i)) :
    𝚺ᴬ₁-Predicate[V] (fun n => Seen p nodes start a (regs n)) :=
  (at_defined (aliases p nodes a) start 0 regs graphs).of_iff (fun _ => seen_iff)

theorem Seen.repeat_at {p nodes} {start limit : V} {a : Nat}
    (regs : V → Store V) (graphs : ∀ i, 𝚺ᴬ₁-Function₁[V] (fun n => regs n i))
    (initial : Seen p nodes start a (regs 0))
    (step : ∀ i < limit, Seen p nodes start a (regs i) → Seen p nodes start a (regs (i+1))) :
    ∀ n ≤ limit, Seen p nodes start a (regs n) := by
  intro n hn
  exact seen_iff.mpr (At.repeat_at regs graphs (seen_iff.mp initial)
    (fun i hi h => seen_iff.mp (step i hi (seen_iff.mpr h))) n hn)

theorem Seen.increment {p nodes start a b i s}
    (here : Seen p nodes start a (s : Store V))
    (closed : StepClosed p I0_387.physicalStep (fun n => n ∈ nodes))
    (row : p a = some (.inc i b)) : Seen p nodes start b (OpenTuring.Store.set s i (s i+1)) := by
  obtain ⟨c,eq,run⟩ := here
  exact (run.increment closed (eq.trans row)).seen

theorem Seen.decrement_zero {p nodes start a b c i s}
    (here : Seen p nodes start a (s : Store V))
    (closed : StepClosed p I0_387.physicalStep (fun n => n ∈ nodes))
    (row : p a = some (.dec i c b)) (zero : s i = 0) : Seen p nodes start c s := by
  obtain ⟨d,eq,run⟩ := here
  exact (run.decrement_zero closed (eq.trans row) zero).seen

theorem Seen.decrement_positive {p nodes start a b c i s} {value : V}
    (here : Seen p nodes start a s)
    (closed : StepClosed p I0_387.physicalStep (fun n => n ∈ nodes))
    (row : p a = some (.dec i c b)) (positive : s i = value+1) :
    Seen p nodes start b (OpenTuring.Store.set s i value) := by
  obtain ⟨d,eq,run⟩ := here
  exact (run.decrement_positive closed (eq.trans row) positive).seen

theorem Seen.stop {p nodes start a s} (here : Seen p nodes start a (s : Store V))
    (closed : OpenTuring.RegisterMachine.Observable.Closed p I0_387.physicalStep (fun n => n ∈ nodes))
    (row : p a = some .halt) : Stops start := by
  obtain ⟨b,eq,run⟩ := here
  exact run.stop closed (eq.trans row)

theorem Seen.register_bound {p nodes a s bound} (here : Seen p nodes (0 : V) a s)
    (bounded : ∀ t, OpenTuring.Arithmetic.Machine.Offset.trace I0_387.offsetMachine t (0 : V) ≤ bound)
    {i : Nat} (active : i ∈ I0_387.Physical.logicalSlot) : s i ≤ bound := by
  obtain ⟨_,_,run⟩ := here
  exact run.register_bound bounded active

/-- Compose two finite relations while allowing equal source observations. -/
def through (q : Program Nat Nat) (left right : List (Nat × Nat)) : List (Nat × Nat) :=
  left.flatMap fun x => (right.filter fun y => q x.2 == q y.1).map fun y => (x.1,y.2)

theorem mem_through {q left right a c} :
    (a,c) ∈ through q left right ↔
      ∃ b d, (a,b) ∈ left ∧ (d,c) ∈ right ∧ q b = q d := by
  simp only [through,List.mem_flatMap,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨⟨u,b⟩,hl,⟨d,v⟩,⟨hr,eq⟩,same⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    exact ⟨b,d,hl,hr,eq⟩
  · rintro ⟨b,d,hl,hr,eq⟩
    exact ⟨(a,b),hl,(d,c),⟨hr,eq⟩,rfl⟩

theorem through_closed {p q r : Program Nat Nat} {left right : List (Nat × Nat)}
    (first : StepClosed p q (fun n => n ∈ left))
    (last : StepClosed q r (fun n => n ∈ right)) :
    StepClosed p r (fun n => n ∈ through q left right) := by
  rintro ⟨a,c⟩ member op row live
  obtain ⟨b,d,ab,dc,same⟩ := mem_through.mp member
  obtain ⟨ns,ok,related⟩ := first (a,b) ab op row live
  cases other : q b with
  | none => simp [successors,row,other] at ok
  | some mid =>
    have nonhalt : mid ≠ .halt := by
      intro eq
      subst mid
      cases op <;> simp [successors,row,other] at ok
      exact live rfl
    obtain ⟨ts,matchLast,inside⟩ := last (d,c) dc mid (same.symm.trans other) nonhalt
    cases final : r c with
    | none => simp [successors,same.symm.trans other,final] at matchLast
    | some out =>
      cases op <;> cases mid <;> cases out <;> simp [successors,row,other] at ok
      all_goals simp [successors,same.symm.trans other,final] at matchLast
      · obtain ⟨rfl,rfl⟩ := ok
        obtain ⟨rfl,rfl⟩ := matchLast
        rename_i slot x y z
        refine ⟨[(x,z)],by simp [successors,row,final],?_⟩
        intro n hn
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
        subst n
        exact mem_through.mpr ⟨y,y,related _ (by simp),inside _ (by simp),rfl⟩
      · obtain ⟨rfl,rfl⟩ := ok
        obtain ⟨rfl,rfl⟩ := matchLast
        rename_i slot xp xz yp yz zp zz
        refine ⟨[(xp,zp),(xz,zz)],by simp [successors,row,final],?_⟩
        intro n hn
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
        rcases hn with rfl | rfl
        · exact mem_through.mpr ⟨yp,yp,related _ (by simp),inside _ (by simp),rfl⟩
        · exact mem_through.mpr ⟨yz,yz,related _ (by simp),inside _ (by simp),rfl⟩
      · exact (live rfl).elim

theorem at_through {q left right start a s} :
    At (through q left right) start a (s : Store V) ↔
      ∃ b, (a,b) ∈ left ∧ Seen q right start b s := by
  simp only [At,Seen,mem_through]
  constructor
  · rintro ⟨c,⟨b,d,hl,hr,eq⟩,run⟩
    exact ⟨b,hl,d,eq.symm,c,hr,run⟩
  · rintro ⟨b,hl,d,eq,c,hr,run⟩
    exact ⟨c,⟨b,d,hl,hr,eq.symm⟩,run⟩

end I0_387Native.Program
