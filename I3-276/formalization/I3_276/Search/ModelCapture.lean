module
public import I3_276.Search.ModelPost
public import I3_276.Proof.ModelPackedDictionary
open OpenTuring (Store)

@[expose] public section

open OpenTuring
namespace I3_276.ModelSearch
open OpenTuring.Calculus.RelationEquations OpenTuring.Machine.Packed OpenTuring.Compiler
open OpenTuring.Equational.SearchProgram
open OpenTuring.Arithmetic.Machine.SourceWords OpenTuring.Arithmetic.Machine.SourceCantor
open Source (CodedLines coded_clear coded_increment)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def startWord (s : (Store M (Fin 12))) (i : Fin 4) : M :=
  if i = 0 then decodeRight (s dc) else if i = 1 then decodeRight (decodeLeft (s dc)) else
  if i = 2 then s tmp else s dc

noncomputable def prepared (s : (Store M (Fin 12))) (i : Fin 4) : (Store M (Fin 12)) :=
  if i = 2 then s else (s.set goal 0).set tmp (startWord s i)

theorem prepare_runs (s : (Store M (Fin 12))) (i : Fin 4) (clean : Scratch s) :
    CodedLines (prepare i) s.code (prepared s i).code := by
  let zeroGoal := s.set goal 0
  let zeroTmp := zeroGoal.set tmp 0
  let selected (n : M) := zeroGoal.set tmp n
  have first := coded_clear goal s
  have second := coded_clear tmp zeroGoal
  have third : (copy dc tmp).Runs .normal zeroTmp.code (selected (s dc)).code := by
    have cp := coded_copy (a := dc) (b := tmp) (by decide) (by decide) (by decide) zeroTmp
      (by simpa [zeroTmp,zeroGoal,Store.set,tmp,goal,u] using clean.auxiliaryEmpty)
    simpa [zeroTmp,zeroGoal,selected,Store.set_set,Store.get_set_other,goal,dc,tmp] using cp
  have part (b : Bool) (n : M) : (dictionaryPart b).Runs .normal (selected n).code
      (selected (if b then decodeLeft n else decodeRight n)).code := by
    have h := coded_dictionaryPart b (selected n)
      (by simpa [selected,zeroGoal,Store.set,goal,tmp,expected] using clean.expectedEmpty)
      (by simpa [selected,zeroGoal,Store.set,goal,tmp,u] using clean.auxiliaryEmpty)
    simpa [selected,Store.set_set] using h
  have hs : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hs with rfl|rfl|rfl|rfl
  · exact .cons first (.cons second (.cons third (.cons (part false _) (.nil _))))
  · exact .cons first (.cons second (.cons third (.cons (part true _) (.cons (part false _) (.nil _)))))
  · exact .nil _
  · exact .cons first (.cons second (.cons third (.nil _)))

noncomputable def started (s : (Store M (Fin 12))) (i : Fin 4) : (Store M (Fin 12)) :=
  let p := prepared s i
  p.set goal (p goal+1)

theorem scan_finish {s : (Store M (Fin 12))} {i : Fin 4} {t : (Store M (Fin 12))} (clean : Scratch s)
    (loop : (Source.whileDecrementing goal (scanBody i)).Runs .normal (started s i).code t.code) :
    (ModelSearch.scan i).Runs .normal s.code t.code := by
  have closed : (scanBody i).closed := by
    have seen : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases seen with rfl|rfl|rfl|rfl <;> rfl
  obtain ⟨middle,first,next⟩ := peel closed (prepared s i) loop
  exact ((prepare_runs s i clean).append (.cons first (.cons next (.nil _)))).block

theorem started_clean (s : (Store M (Fin 12))) (i : Fin 4) (clean : Scratch s) : Scratch (started s i) := by
  by_cases h : i = 2 <;> simpa [Scratch.iff_fields,started,prepared,h,Store.set,goal,tmp,expected,tok,u]
    using Scratch.iff_fields.mp clean

theorem scan_total (s : (Store M (Fin 12))) (i : Fin 4) (clean : Scratch s) :
    ∃ t : (Store M (Fin 12)), (ModelSearch.scan i).Runs .normal s.code t.code ∧ Scratch t ∧ t goal = 0 ∧
      ∀ r ∉ [goal,tmp,fr,gues], t r = s r := by
  obtain ⟨t,loop,hc,hg,preserved⟩ := coded_scanLoop_total i (started s i) (started_clean s i clean)
  refine ⟨t,scan_finish clean loop,hc,hg,?_⟩
  intro r outside
  rw [preserved r outside]
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at outside
  have goalOutside : r ≠ 2 := outside.1
  have tmpOutside : r ≠ 8 := outside.2.1
  by_cases h : i = 2 <;> simp [started,prepared,h,Store.set,goalOutside,tmpOutside]

theorem scan_exact (s : (Store M (Fin 12))) (i : Fin 4) (clean : Scratch s) (pending : i = 2 → s goal = 0)
    (tokens dictionary front : M)
    (parsed : InternalDictionary.Reads (bias i : M) (startWord s i) tokens dictionary)
    (frontMatches : s fr = emitVector tokens front) :
    (ModelSearch.scan i).Runs .normal s.code (modelScanner s 0 dictionary front).code := by
  have wait : started s i goal = 1 := by
    have pendingAtGoal : i = 2 → s 2 = 0 := pending
    by_cases h : i = 2 <;> simp [started,prepared,h,pendingAtGoal,Store.set,goal,tmp]
  have dict : started s i tmp = startWord s i := by
    by_cases h : i = 2 
    · subst i; simp [started,prepared,startWord,Store.set,goal,tmp]
    · simp [started,prepared,h,Store.set,goal,tmp]
  have same : started s i fr = s fr := by
    by_cases h : i = 2 <;> simp [started,prepared,h,Store.set,goal,tmp,fr]
  have run := coded_scan_consumes i (started s i) (started_clean s i clean) tokens dictionary front
    wait (dict.trans parsed.2) (same.trans frontMatches) parsed.1
  have out : modelScanner (started s i) 0 dictionary front = modelScanner s 0 dictionary front := by
    funext r
    by_cases h : i = 2 <;> by_cases g : r = 2 <;> by_cases d : r = 8 <;> by_cases f : r = 3 <;>
      simp [started,prepared,h,modelScanner,Store.set,g,d,f]
  rw [out] at run
  exact scan_finish clean run

end I3_276.ModelSearch
