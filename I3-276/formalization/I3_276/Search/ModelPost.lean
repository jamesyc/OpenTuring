module
public import I3_276.Search.ModelProgram
public import OpenTuring.Search.Arithmetic.ProgramEquivalence

open OpenTuring (Store)

open OpenTuring.Arithmetic.InternalTrace (Chain tabulateVector)
@[expose] public section

open OpenTuring
namespace I3_276.ModelSearch
open OpenTuring.Calculus.RelationEquations OpenTuring.Machine.Packed OpenTuring.Compiler
open Source
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

private theorem chain_drop {e : M → M → Prop} {n a b : M} (w : Chain e (n+1) a b) :
    ∃ m, e a m ∧ Chain e n m b := by
  obtain ⟨v,_,first,last,steps⟩ := w
  obtain ⟨out,len,eq⟩ := tabulateVector (fun i : M => v.[i+1]) (by definability) (n+1)
  refine ⟨v.[1],?_,out,len,?_,?_,?_⟩
  · simpa only [first,zero_add] using steps 0 (lt_of_le_of_lt (Arithmetic.zero_le _) (lt_add_one _))
  · rw [eq 0 (lt_of_le_of_lt (Arithmetic.zero_le _) (lt_add_one _)),zero_add]
  · rw [eq n (lt_add_one _),last]
  · intro i h
    rw [eq _ (h.trans (lt_add_one _)),eq _ (by simpa only [add_comm] using add_lt_add_right h 1)]
    exact steps (i+1) (by simpa only [add_comm] using add_lt_add_right h 1)

private theorem inner_extract {body : (Program (Fin 12))} {u v : M} {flow : Compiler.Flow} (closed : body.closed)
    (h : (.seq body (continue_ 1) : (Program (Fin 12))).Runs flow u v)
    (kind : flow = .repeatAt 0 ∨ flow = .normal) :
    flow = .repeatAt 0 ∧ body.Runs .normal u v := by
  obtain ⟨n,last,walk,end_⟩ := h
  have stop : n = 0 := by
    by_contra nz
    obtain ⟨tr,_,_,_,edges⟩ := walk
    obtain ⟨mid,_,invalid⟩ := edges 0 (pos_iff_ne_zero.mpr nz)
    cases (show Compiler.Flow.repeatAt 0 = .repeatAt 1 from invalid.1)
  obtain ⟨tr,_,first,final,_⟩ := walk
  have same : last = u := by simpa [stop,first] using final.symm
  rw [same] at end_
  rcases end_ with left | ⟨mid,first,cont⟩
  · have possibilities := left.closed_flow closed
    rcases kind with rfl|rfl <;> simp [Compiler.Flow.leftInput] at possibilities
  · rcases kind with rfl|rfl
    · exact ⟨rfl,cont.2 ▸ first⟩
    · cases (show Compiler.Flow.normal = .repeatAt 1 from cont.1)

theorem peel {r : (Fin 12)} {body : (Program (Fin 12))} (closed : body.closed) (s : (Store M (Fin 12))) {t : M}
    (run : (whileDecrementing r body).Runs .normal (s.set r (s r+1)).code t) :
    ∃ middle, body.Runs .normal s.code middle ∧ (whileDecrementing r body).Runs .normal middle t := by
  let raised := s.set r (s r+1)
  have nonzero : raised r ≠ 0 := by simp [raised]
  have reduce : raised.set r (raised r - 1) = s := by simp [raised,Store.set_set,Store.set_same]
  obtain ⟨steps,last,chain,finish⟩ := run
  rcases zero_or_succ steps with empty | ⟨n,count⟩
  · obtain ⟨v,_,first,final,_⟩ := chain
    have same : last = raised.code := by simpa [empty,first,raised] using final.symm
    rw [same] at finish
    rcases finish with first | ⟨_,_,inner⟩
    · change (_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _) at first
      rcases first with ⟨_,hz,_⟩ | ⟨h,_,_⟩
      · exact (nonzero (by simpa only [Store.ofCode_code] using hz)).elim
      · cases h
    · cases (inner_extract closed inner (Or.inr rfl)).1
  · rw [count] at chain
    obtain ⟨middle,⟨mid,dec,inner⟩,rest⟩ := chain_drop chain
    change (_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _) at dec
    rcases dec with ⟨h,_,_⟩ | ⟨_,_,state⟩
    · cases h
    have eq : mid = s.code := by
      simpa only [Store.ofCode_code,Store.writeCode,reduce,raised] using state
    rw [eq] at inner
    exact ⟨middle,(inner_extract closed inner (Or.inl rfl)).2,n,last,rest,finish⟩

end I3_276.ModelSearch
