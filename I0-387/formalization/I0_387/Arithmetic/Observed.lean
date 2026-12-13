module
public import I0_387.Arithmetic.Alias
public import I0_387.Arithmetic.Split


/-! Finite macro layouts can be linked by equality of their next observable
instructions. Pure return addresses need not coincide. The arithmetic loop
proofs are reused on the linked finite relation. -/
@[expose] public section
namespace I0_387Native.Program
open OpenTuring.RegisterMachine.Observable (Program Instr successors)
open I0_387Native.Physical

def Matches (q : Program Nat Nat) (site : Nat → Nat) (count : Nat) :
    Option (Instr Nat Nat) → Option (Instr Nat Nat) → Prop
  | none, _ | some .halt, _ => True
  | some (.inc r a), some (.inc t b) => r = t ∧ a < count ∧ q b = q (site a)
  | some (.dec r b a), some (.dec t d c) =>
      r = t ∧ a < count ∧ b < count ∧ q c = q (site a) ∧ q d = q (site b)
  | _, _ => False

instance {q site count a b} : Decidable (Matches q site count a b) := by
  cases a with
  | none => exact isTrue trivial
  | some a =>
    cases a with
    | halt => exact isTrue trivial
    | inc r x =>
      cases b with
      | none => exact isFalse id
      | some b => cases b <;> dsimp [Matches] <;> infer_instance
    | dec r y x =>
      cases b with
      | none => exact isFalse id
      | some b => cases b <;> dsimp [Matches] <;> infer_instance

def Observes (p q : Program Nat Nat) (site : Nat → Nat) (count : Nat) : Prop :=
  ∀ a : Fin count, Matches q site count (p a) (q (site a))

instance {p q site count} : Decidable (Observes p q site count) :=
  inferInstanceAs (Decidable (∀ a : Fin count, Matches q site count (p a) (q (site a))))

def observationNodes (q : Program Nat Nat) (site : Nat → Nat) (count : Nat)
    (nodes : List (Nat × Nat)) : List (Nat × Nat) :=
  (List.range count).flatMap fun a =>
    (nodes.filter fun n => q n.1 == q (site a)).map fun n => (a,n.2)

theorem mem_observationNodes {q site count nodes a c} :
    (a,c) ∈ observationNodes q site count nodes ↔
      a < count ∧ ∃ b, (b,c) ∈ nodes ∧ q b = q (site a) := by
  simp only [observationNodes,List.mem_flatMap,List.mem_range,List.mem_map,
    List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨i,hi,⟨b,d⟩,⟨inside,same⟩,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨hi,b,inside,same⟩
  · rintro ⟨ha,b,inside,same⟩
    exact ⟨a,ha,(b,c),⟨inside,same⟩,rfl⟩

theorem observation_closed {p q site count nodes}
    (rows : Observes p q site count)
    (closed : StepClosed q I0_387.physicalStep (fun n => n ∈ nodes)) :
    StepClosed p I0_387.physicalStep (fun n => n ∈ observationNodes q site count nodes) := by
  rintro ⟨a,c⟩ member op row live
  obtain ⟨bound,b,inside,same⟩ := mem_observationNodes.mp member
  have matched := rows ⟨a,bound⟩
  change Matches q site count (p a) (q (site a)) at matched
  rw [row] at matched
  cases op with
  | halt => exact (live rfl).elim
  | inc r target =>
    cases source : q (site a) with
    | none => simp [source,Matches] at matched
    | some mid =>
      cases mid <;> simp only [source,Matches] at matched
      obtain ⟨rfl,small,eq⟩ := matched
      have src := same.trans source
      obtain ⟨next,ok,related⟩ := closed (b,c) inside _ src (by simp)
      cases actual : I0_387.physicalStep c with
      | none => simp [successors,src,actual] at ok
      | some out =>
        cases out <;> simp [successors,src,actual] at ok
        obtain ⟨rfl,rfl⟩ := ok
        refine ⟨_,by simp [successors,row,actual]; rfl,?_⟩
        intro n hn
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
        subst n
        exact mem_observationNodes.mpr ⟨small,_,related _ (by simp),eq⟩
  | dec r no yes =>
    cases source : q (site a) with
    | none => simp [source,Matches] at matched
    | some mid =>
      cases mid <;> simp only [source,Matches] at matched
      obtain ⟨rfl,positiveBound,zeroBound,positiveMatches,zeroMatches⟩ := matched
      have src := same.trans source
      obtain ⟨next,ok,related⟩ := closed (b,c) inside _ src (by simp)
      cases actual : I0_387.physicalStep c with
      | none => simp [successors,src,actual] at ok
      | some out =>
        cases out <;> simp [successors,src,actual] at ok
        obtain ⟨rfl,rfl⟩ := ok
        refine ⟨_,by simp [successors,row,actual]; rfl,?_⟩
        intro n hn
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
        rcases hn with rfl | rfl
        · exact mem_observationNodes.mpr ⟨zeroBound,_,related _ (by simp),zeroMatches⟩
        · exact mem_observationNodes.mpr ⟨positiveBound,_,related _ (by simp),positiveMatches⟩

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem at_observation {q site count nodes a start s} :
    At (observationNodes q site count nodes) start a (s : Store V) ↔
      a < count ∧ Seen q nodes start (site a) s := by
  simp only [At,Seen,mem_observationNodes]
  constructor
  · rintro ⟨c,⟨small,b,inside,same⟩,run⟩
    exact ⟨small,b,same,c,inside,run⟩
  · rintro ⟨small,b,same,c,inside,run⟩
    exact ⟨c,⟨small,b,inside,same⟩,run⟩

def transferCode (src dst : Nat) : Program Nat Nat
  | 0 => some (.dec src 2 1)
  | 1 => some (.inc dst 0)
  | _ => none

def duplicateCode (src a b : Nat) : Program Nat Nat
  | 0 => some (.dec src 3 1)
  | 1 => some (.inc a 2)
  | 2 => some (.inc b 0)
  | _ => none

def drainCode (src : Nat) : Program Nat Nat
  | 0 => some (.dec src 1 0)
  | _ => none

def pairCode (a b out : Nat) : Program Nat Nat
  | 0 => some (.dec b 3 1)
  | 1 => some (.inc a 2)
  | 2 => some (.inc out 0)
  | 3 => some (.dec a 7 4)
  | 4 => some (.dec a 6 5)
  | 5 => some (.inc b 4)
  | 6 => some (.inc out 0)
  | _ => none

def splitCode (src a b : Nat) : Program Nat Nat
  | 0 => some (.dec src 5 1)
  | 1 => some (.inc b 2)
  | 2 => some (.dec a 3 0)
  | 3 => some (.dec b 0 4)
  | 4 => some (.inc a 3)
  | _ => none

variable {p : Program Nat Nat} {nodes : List (Nat × Nat)}
variable (closed : StepClosed p I0_387.physicalStep (fun n => n ∈ nodes))
include closed

theorem Seen.move {site src dst start s}
    (here : Seen p nodes start (site 0) (s : Store V))
    (rows : Observes (transferCode src dst) p site 3) (distinct : src ≠ dst) :
    Seen p nodes start (site 2) (OpenTuring.Store.set (OpenTuring.Store.set s src 0) dst (s dst+s src)) := by
  have localHere := at_observation.mpr (And.intro (by decide : 0 < 3) here)
  have done := localHere.transfer (observation_closed rows closed) rfl rfl distinct
  exact (at_observation.mp done).2

theorem Seen.copy {site src a b start s}
    (here : Seen p nodes start (site 0) (s : Store V))
    (rows : Observes (duplicateCode src a b) p site 4)
    (sa : src ≠ a) (sb : src ≠ b) (ab : a ≠ b) :
    Seen p nodes start (site 3) (OpenTuring.Store.set (OpenTuring.Store.set (OpenTuring.Store.set s src 0) a (s a+s src)) b (s b+s src)) := by
  have localHere := at_observation.mpr (And.intro (by decide : 0 < 4) here)
  have done := localHere.duplicate (observation_closed rows closed) rfl rfl rfl sa sb ab
  exact (at_observation.mp done).2

theorem Seen.erase {site src start s}
    (here : Seen p nodes start (site 0) (s : Store V))
    (rows : Observes (drainCode src) p site 2) :
    Seen p nodes start (site 1) (OpenTuring.Store.set s src 0) := by
  have localHere := at_observation.mpr (And.intro (by decide : 0 < 2) here)
  have done := localHere.drain (observation_closed rows closed) rfl
  exact (at_observation.mp done).2

theorem Seen.pairing {site a b out start s}
    (here : Seen p nodes start (site 0) (s : Store V))
    (rows : Observes (pairCode a b out) p site 8)
    (ab : a ≠ b) (ao : a ≠ out) (bo : b ≠ out) :
    Seen p nodes start (site 7) (paired a b out s) := by
  have localHere := at_observation.mpr (And.intro (by decide : 0 < 8) here)
  let shape : PairRows (pairCode a b out) 0 7 a b out :=
    ⟨1,2,3,4,5,6,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have done := localHere.pair (observation_closed rows closed) shape ab ao bo
  exact (at_observation.mp done).2

theorem Seen.splitting {site src a b start s}
    (here : Seen p nodes start (site 0) (s : Store V))
    (rows : Observes (splitCode src a b) p site 6)
    (sa : src ≠ a) (sb : src ≠ b) (ab : a ≠ b) :
    Seen p nodes start (site 5)
      (unpaired a b (OpenTuring.Store.set s src 0) (OpenTuring.Internal.cantor (s a) (s b)+s src)) := by
  have localHere := at_observation.mpr (And.intro (by decide : 0 < 6) here)
  let shape : SplitRows (splitCode src a b) 0 5 src a b :=
    ⟨1,2,3,4,rfl,rfl,rfl,rfl,rfl⟩
  have done := localHere.split (observation_closed rows closed) shape sa sb ab
  exact (at_observation.mp done).2

end I0_387Native.Program
