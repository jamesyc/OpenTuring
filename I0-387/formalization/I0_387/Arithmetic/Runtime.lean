module
public import I0_387.Arithmetic.Physical


/-! Each decoded observable instruction advances the actual model trace and
updates precisely one logical register. The representation has nine active
registers and uses the literal machine's fixed physical permutation. -/
@[expose] public section
namespace I0_387Native.Physical
open OpenTuring.Machine.Offset OpenTuring.Arithmetic.Machine.Offset I0_387.Physical
open OpenTuring.RegisterMachine.Observable (Instr)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

abbrev Store (V : Type) := Nat → V

def layout (s : Store V) := logicalSlot.map s

private theorem split_at {slots : List Nat} (unique : slots.Nodup) {i : Nat}
    (hi : i < slots.length) (s : Store V) :
    ∃ pre post : List V, pre.length = i ∧
      slots.map s = pre ++ s slots[i] :: post ∧
      ∀ v, slots.map (OpenTuring.Store.set s slots[i] v) = pre ++ v :: post := by
  induction slots generalizing i with
  | nil => contradiction
  | cons a tail ih =>
    obtain ⟨fresh,tailOK⟩ := List.nodup_cons.mp unique
    cases i with
    | zero =>
      refine ⟨[],tail.map s,rfl,rfl,fun v => ?_⟩
      simp only [List.getElem_cons_zero,List.map_cons,List.nil_append]
      congr 1
      · simp [OpenTuring.Store.set]
      · apply List.map_congr_left
        intro j hj
        have ne : j ≠ a := fun eq => fresh (eq ▸ hj)
        simp [OpenTuring.Store.set, ne]
    | succ i =>
      have inner : i < tail.length := by simpa using hi
      obtain ⟨pre,post,len,old,new⟩ := ih tailOK inner
      refine ⟨s a :: pre, post, by simp [len], ?_, ?_⟩
      · simp only [List.map_cons, List.getElem_cons_succ, List.cons_append, old]
      · intro v
        have neq : a ≠ tail[i] := fun eq => fresh (eq ▸ List.getElem_mem inner)
        simp [List.map_cons,OpenTuring.Store.set,neq] at *
        exact new v

theorem split_layout {i : Nat} (hi : i < 9) (s : Store V) :
    ∃ pre post : List V, pre.length = i ∧
      layout s = pre ++ s (logicalSlot.getD i 9) :: post ∧
      ∀ v, layout (OpenTuring.Store.set s (logicalSlot.getD i 9) v) = pre ++ v :: post := by
  have bound : i < logicalSlot.length := hi
  have atSlot : logicalSlot.getD i 9 = logicalSlot[i] := by simp [List.getD,bound]
  rw [atSlot]
  exact split_at (slots := logicalSlot) (by decide) bound s

noncomputable def nextState (op : Instr Nat Nat) (s : Store V) : Option (Nat × Store V) := by
  classical
  exact match op with
  | .halt => none
  | .inc i a => some (a,OpenTuring.Store.set s i (s i+1))
  | .dec i b a => if s i = 0 then some (b,s) else some (a,OpenTuring.Store.set s i (s i-1))

def represents (a : Nat) (s : Store V) (c : V) : Prop :=
  ∃ gap l, c = fullFrame a gap l (layout s)

def DecodedAction (s : Store V) (c : V) (op : Instr Nat Nat) : Prop :=
  match nextState op s with
  | none => Stops c
  | some (b,t) => ∃ n d, 0 < n ∧ trace I0_387.offsetMachine n c = d ∧ represents b t d

private theorem sound_observable {a op} (ok : ActionSound (V := V) a (.observe op))
    (s : Store V) (gap l : V) :
    DecodedAction s (fullFrame a gap l (layout s)) op := by
  cases ok with
  | halt stop => exact stop gap l _
  | inc i hi exec =>
    obtain ⟨pre,post,len,old,new⟩ := split_layout hi s
    rw [old]
    obtain ⟨n,pos,run⟩ := exec gap l pre post _ len
    exact ⟨n,_,pos,run,gap+1,l,by rw [new]⟩
  | dec i hi pos zero =>
    obtain ⟨pre,post,len,old,new⟩ := split_layout hi s
    by_cases value : s (logicalSlot.getD i 9) = 0
    · simp only [DecodedAction,nextState,value,ite_true]
      simp only [value] at old
      obtain ⟨n,positive,run⟩ := zero gap l pre post len
      rw [old]
      exact ⟨n,_,positive,run,gap,l,by rw [old]⟩
    · simp only [DecodedAction,nextState,value,ite_false]
      have count : s (logicalSlot.getD i 9) - 1 + 1 = s (logicalSlot.getD i 9) :=
        sub_add_self_of_le (one_le_of_zero_lt _ (pos_iff_ne_zero.mpr value))
      have old' := old
      rw [←count] at old'
      rw [old']
      obtain ⟨n,positive,run⟩ := pos gap l pre post (s (logicalSlot.getD i 9)-1) len
      exact ⟨n,_,positive,run,gap+1,l,by rw [new]⟩

private theorem prepend {s : Store V} {c d op} (first : PositiveRun c d)
    (next : DecodedAction s d op) : DecodedAction s c op := by
  obtain ⟨n,positive,beginRun⟩ := first
  unfold DecodedAction at *
  cases eq : nextState op s with
  | none =>
    rw [eq] at next
    dsimp only
    obtain ⟨m,stop⟩ := next
    exact ⟨n+m,by rwa [trace_add,beginRun]⟩
  | some state =>
    obtain ⟨b,t⟩ := state
    rw [eq] at next
    dsimp only
    obtain ⟨m,e,_,last,frame⟩ := next
    exact ⟨n+m,e,lt_of_lt_of_le positive (by simp),by rw [trace_add,beginRun,last],frame⟩

theorem observe_sound {fuel a op} (ok : observe fuel a = some op)
    (s : Store V) (gap l : V) : DecodedAction s (fullFrame a gap l (layout s)) op := by
  induction fuel generalizing a with
  | zero => contradiction
  | succ fuel ih =>
    cases d : dispatch a with
    | none => simp [observe,d] at ok
    | some event =>
      have hw := dispatch_sound (V := V) d
      cases event with
      | observe e =>
        have eq : e = op := by simpa [observe,d] using ok
        subst op
        exact sound_observable hw s gap l
      | pure b =>
        have next := ih (a := b) (by simpa [observe,d] using ok)
        cases hw with
        | pure move => exact prepend (move gap l _) next

theorem implements {a op} (decoded : I0_387.physicalStep a = some op)
    {s : Store V} {c : V} (frame : represents a s c) : DecodedAction s c op := by
  obtain ⟨gap,l,rfl⟩ := frame
  exact observe_sound decoded s gap l

end I0_387Native.Physical
