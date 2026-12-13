module
public import OpenTuring.Machine.Binary.Terminal.Projection

@[expose] public section
namespace OpenTuring.Machine.Binary.Terminal
variable {m n : Nat}

/-- Append working states with no incoming edge from the original program. -/
def TM.pad (M : TM m) (size : m ≤ n) : TM n where
  trans q b :=
    if h : q.val < m then
      let t := M.trans ⟨q.val,h⟩ b
      ⟨t.write,t.dir,t.next.map (Fin.castLE size)⟩
    else .go false .right q

theorem TM.pad_trans (M : TM m) (size : m ≤ n) (q : Fin m) (b : Bool) :
    (M.pad size).trans (Fin.castLE size q) b =
      ⟨(M.trans q b).write,(M.trans q b).dir,(M.trans q b).next.map (Fin.castLE size)⟩ := by
  simp only [TM.pad, Fin.val_castLE, q.isLt, ↓reduceDIte, Fin.eta]

theorem TM.pad_partialTable (M : TM m) (size : m ≤ n) (q : Fin m) (b : Bool) :
    (M.pad size).partialTable (Fin.castLE size q) b =
      (M.partialTable q b).map (fun r => ⟨r.write,r.direction,Fin.castLE size r.next⟩) := by
  rw [TM.partialTable, M.pad_trans]
  simp only [Transition.toAction, Option.map_map, TM.partialTable, Function.comp_def]

def Config.pad (c : Config m) (size : m ≤ n) : Config n :=
  ⟨c.state.map (Fin.castLE size),c.head,c.tape⟩

theorem TM.step_pad (M : TM m) (size : m ≤ n) (c : Config m) :
    (M.pad size).step (c.pad size) = (M.step c).pad size := by
  rcases c with ⟨_ | q,x,t⟩
  · rfl
  · simp only [TM.step, Config.pad, Option.map_some, M.pad_trans]

theorem TM.steps_pad (M : TM m) (size : m ≤ n) (i : Nat) (c : Config m) :
    (M.pad size).steps i (c.pad size) = (M.steps i c).pad size := by
  induction i with
  | zero => rfl
  | succ i ih => rw [TM.steps_succ', TM.steps_succ', ih, M.step_pad]

theorem TM.halts_pad_iff [NeZero m] [NeZero n] (M : TM m) (size : m ≤ n) :
    (M.pad size).Halts ↔ M.Halts := by
  have start : (Config.init (N := m)).pad size = Config.init := rfl
  constructor
  · rintro ⟨i,h⟩
    rw [← start, M.steps_pad] at h
    exact ⟨i,Option.map_eq_none_iff.mp h⟩
  · rintro ⟨i,h⟩
    refine ⟨i,?_⟩
    rw [← start, M.steps_pad]
    exact Option.map_eq_none_iff.mpr h

end OpenTuring.Machine.Binary.Terminal
