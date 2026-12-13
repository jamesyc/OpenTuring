module
public import I3_276.Search.ModelTotal
public import I3_276.Search.ModelGates
open OpenTuring (Store)

@[expose] public section

open OpenTuring
open OpenTuring.Encoding.Words

namespace I3_276.ModelSearch
open OpenTuring.Calculus.RelationEquations OpenTuring.Machine.Packed OpenTuring.Compiler
open OpenTuring.Equational.SearchProgram
open OpenTuring.Calculus.RelationEquations.Guarded.Templates (Instruction)
open Search.RowPaths (Tree Event tree Gate Value Registers events literals update check certificate walks emits_row)
open OpenTuring.Arithmetic.Machine.SourceWords OpenTuring.Arithmetic.Machine.SourceCantor
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic
variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def coordinate (dict : M) (rs : Fin 4 → M) (i : Fin 4) : M :=
  if i = 0 then decodeRight dict else if i = 1 then decodeRight (decodeLeft dict)
  else if i = 2 then rs 1 else dict

def Reading (dict : M) (f rs : Fin 4 → M) :=
  ∀ i, InternalDictionary.Reads (bias i : M) (coordinate dict rs i) (f i) (rs i)

theorem dictionaryExists (w : M) (f : Fin 4 → M) (a : M) (h : InternalDictionary.Choice w f a) :
    ∃ rs : Fin 4 → M, Reading w f rs ∧ rs 0 = a := by
  obtain ⟨first,⟨b,c,second,third⟩,⟨d,fourth⟩⟩ := h
  refine ⟨![a,b,c,d],?_,rfl⟩
  intro i
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact first
  · exact second
  · exact third
  · exact fourth

inductive FrontFit (f : Fin 4 → M) : List Instruction → M × M → M × M → Prop
  | nil (v) : FrontFit f [] v v
  | literal (t : Token) : FrontFit f more (l,r) finish →
      FrontFit f (.literal t :: more) (cons (t.arity : M) (t.tag : M) l,r) finish
  | capture (i : Fin 4) : FrontFit f more (l,r) finish →
      FrontFit f (.capture i :: more) (emitVector (f i) l,r) finish
  | reverse : FrontFit f more (r,l) finish → FrontFit f (.reverse :: more) (l,r) finish

theorem fitSide (f : Fin 4 → M) (is : List Instruction) {more : List Instruction} {l r : M} {out}
    (side : .reverse ∉ is) (tail : FrontFit f more (l,r) out) :
    FrontFit f (is ++ more) (emitVector (Physical.readWord f is) l,r) out := by
  induction is with
  | nil => simpa [Physical.readWord] using tail
  | cons i is ih =>
    simp only [List.mem_cons,not_or] at side
    have next := ih side.2
    cases i with
    | reverse => exact (side.1 rfl).elim
    | capture k =>
      simpa [Physical.readWord,emitVector_append] using FrontFit.capture k next
    | literal t => simpa [Physical.readWord] using FrontFit.literal t next

theorem fitRow (f : Fin 4 → M) (c : Enumeration.Choice) (tail : M) :
    FrontFit f (literals (events c))
      (emitVector (Physical.readWord f c.sides.1) tail,emitVector (Physical.readWord f c.sides.2) tail)
      (tail,tail) := by
  rw [emits_row,List.append_assoc]
  have right := fitSide f c.sides.2 (Enumeration.one_exchange c).2 (.nil (tail,tail))
  simp only [List.append_nil] at right
  exact fitSide f _ (Enumeration.one_exchange c).1 (.reverse right)

inductive EventRun : Event → (Store M (Fin 12)) → (Store M (Fin 12)) → Prop
  | emit : (ModelSearch.instruction i).Runs .normal s.code t.code → EventRun (.emit i) s t
  | read : (read goal).Runs .normal s.code t.code → EventRun .read s t
  | positive : s (if b then tmp else goal) ≠ 0 →
      EventRun (.test b true) s (s.set (if b then tmp else goal) (s (if b then tmp else goal)-1))
  | zero : s (if b then tmp else goal) = 0 → EventRun (.test b false) s s

inductive LineRun : List Event → (Store M (Fin 12)) → (Store M (Fin 12)) → Prop
  | nil : LineRun [] s s
  | cons : EventRun e s t → LineRun es t last → LineRun (e::es) s last

theorem realizeTree {p : Tree} {ds es} {s t : (Store M (Fin 12))}
    (w : p.walk ds = some es) (run : LineRun es s t) : (code p).Runs .normal s.code t.code := by
  induction p generalizing ds es s t with
  | done =>
    cases ds <;> simp [Tree.walk] at w
    subst es
    cases run
    exact ⟨rfl,rfl⟩
  | token i p ih =>
    cases h : p.walk ds <;> simp [Tree.walk,h] at w
    subst es
    cases run with
    | cons first tail => cases first with | emit ok => exact Program.Runs.rightExit ok (ih h tail) rfl
  | read p ih =>
    cases h : p.walk ds <;> simp [Tree.walk,h] at w
    subst es
    cases run with
    | cons first tail => cases first with | read ok => exact Program.Runs.rightExit ok (ih h tail) rfl
  | test b x y xh yh =>
    cases ds with
    | nil => simp [Tree.walk] at w
    | cons d ds =>
      cases d
      · cases h : y.walk ds <;> simp [Tree.walk,h] at w
        subst es
        cases run with
        | cons first tail => cases first with | zero hz => exact test_zero hz (yh h tail)
      · cases h : x.walk ds <;> simp [Tree.walk,h] at w
        subst es
        cases run with
        | cons first tail => cases first with | positive hp => exact test_pos hp (xh h tail)

structure Abstract (rs : Fin 4 → M) (stream init dict mark index unused : M) (a : Registers) (s : (Store M (Fin 12))) : Prop where
  clean : Scratch s
  dictionary : s dc = dict
  queue : s pl = suffix a.level stream
  pending : s goal = value rs stream init a.g
  temp : s tmp = value rs stream init a.t
  marker : s gues = mark
  origin : s np = index
  spare : s 11 = unused

local macro "regs" : tactic => `(tactic|
  simp_all [Store.set,np,pl,goal,fr,gues,lv,dc,u,tmp,tok,expected,Scratch.iff_fields,modelScanner])
  
theorem one {f rs : Fin 4 → M} {stream init dict mark index unused : M} {a b s e pre more ends}
    (reading : Reading dict f rs) (state : Abstract rs stream init dict mark index unused a s)
    (test : update e a = some (pre,b)) (valid : ∀ g ∈ pre, holds rs stream init g)
    (fit : FrontFit f (literals (e::more)) (s fr,s lv) ends) :
    ∃ t : (Store M (Fin 12)), EventRun e s t ∧ Abstract rs stream init dict mark index unused b t ∧
      FrontFit f (literals more) (t fr,t lv) ends := by
  obtain ⟨clean,hd,hp,hg,ht,hm,hi,hu⟩ := state
  have he := clean.expectedEmpty
  have hk := clean.tokenEmpty
  have haux := clean.auxiliaryEmpty
  cases e with
  | read =>
    by_cases z : a.g = .zero
    · simp [update,z] at test
      obtain ⟨rfl,rfl⟩ := test
      have run := coded_read (dst := goal) (by decide) (by decide) s hk haux
      refine ⟨_,.read run,?_,?_⟩
      · constructor <;> (try simp only [value,suffix] at *) <;> (try regs) <;> rfl
      · simpa [literals,Store.set,goal,pl,fr,lv] using fit
    · simp [update,z] at test
  | test useTmp d =>
    cases useTmp <;> cases d <;> simp only [update,↓reduceIte,Bool.false_eq_true] at test <;>
      obtain ⟨rfl,rfl⟩ := test
    · have z := valid _ List.mem_cons_self
      change value _ _ _ _ = 0 at z
      exact ⟨s,.zero (hg.trans z),⟨clean,hd,hp,hg.trans z,ht,hm,hi,hu⟩,fit⟩
    · have z := valid _ List.mem_cons_self
      change value _ _ _ _ ≠ 0 at z
      refine ⟨_,.positive (hg ▸ z),?_,?_⟩
      · constructor <;> (try simp only [value] at *) <;> (try regs) <;> rfl
      · simpa [literals,Store.set,goal,fr,lv] using fit
    · have z := valid _ List.mem_cons_self
      change value _ _ _ _ = 0 at z
      exact ⟨s,.zero (ht.trans z),⟨clean,hd,hp,hg,ht.trans z,hm,hi,hu⟩,fit⟩
    · have z := valid _ List.mem_cons_self
      change value _ _ _ _ ≠ 0 at z
      refine ⟨_,.positive (ht ▸ z),?_,?_⟩
      · constructor <;> (try simp only [value] at *) <;> (try regs) <;> rfl
      · simpa [literals,Store.set,tmp,fr,lv] using fit
  | emit i =>
    change FrontFit f (i :: literals more) (s fr,s lv) ends at fit
    generalize eq : (s fr,s lv) = pair at fit
    cases i with
    | reverse =>
      simp [update] at test
      obtain ⟨rfl,rfl⟩ := test
      cases fit with
      | reverse tail =>
        obtain ⟨l,r⟩ := Prod.mk.inj eq
        change s 3 = _ at l
        change s 5 = _ at r
        refine ⟨_,.emit (coded_exchange s haux),?_,?_⟩
        · constructor <;> (try regs) <;> rfl
        · simpa [Store.set,fr,lv,l,r] using tail
    | literal token =>
      simp [update] at test
      obtain ⟨rfl,rfl⟩ := test
      cases fit with
      | @literal _ l r _ _ tail =>
        rcases Prod.mk.inj eq with ⟨left,right⟩
        change s 5 = _ at right
        have exactFront : modelLiteralEffect token s = (s.set fr l).set gues (s gues) := by
          simp only [modelLiteralEffect,left,Arithmetic.Machine.SourceWords.tail_cons,emitVector_arity,
            Arithmetic.Machine.SourceWords.decodeLeft_cons,Arithmetic.Machine.SourceWords.decodeRight_cons,
            (decode_pairValue _ _).1,and_self,↓reduceIte]
        have run := coded_literalToken token s clean
        rw [exactFront] at run
        refine ⟨_,.emit run,?_,?_⟩
        · constructor <;> (try regs) <;> rfl
        · simpa [Store.set,gues,fr,lv,right] using tail
    | capture i =>
      by_cases bad : i = 2 ∧ (a.t ≠ .after 1 ∨ a.g ≠ .zero)
      · simp [update,bad] at test
      simp [update,bad] at test
      obtain ⟨rfl,rfl⟩ := test
      cases fit with
      | @capture _ l r _ _ tail =>
        obtain ⟨left,right⟩ := Prod.mk.inj eq
        change s 5 = _ at right
        have both (hc : i = 2) : a.t = .after 1 ∧ a.g = .zero :=
          ⟨Classical.byContradiction fun h => bad ⟨hc,Or.inl h⟩,Classical.byContradiction fun h => bad ⟨hc,Or.inr h⟩⟩
        have pending (hc : i=2) : s goal = 0 := by rw [(both hc).2] at hg; exact hg
        have eq : startWord s i = coordinate dict rs i := by
          by_cases hc : i = 2
          · subst i
            simpa [startWord,coordinate,value,(both rfl).1] using ht
          · have dictionary : s 6 = dict := hd
            simp [startWord,coordinate,hc,dictionary]
        have h := reading i
        rw [←eq] at h
        have run := scan_exact s i clean pending (f i) (rs i) l h left
        refine ⟨_,.emit run,?_,?_⟩
        · constructor <;> (try simp only [value]) <;> (try regs) <;> rfl
        · simpa [modelScanner,Store.set,goal,tmp,fr,lv,right] using tail

theorem all {f rs : Fin 4 → M} {stream init dict mark index unused : M} {a b s es gs ends}
    (reading : Reading dict f rs) (al : Abstract rs stream init dict mark index unused a s)
    (checked : check es a = some (gs,b)) (valid : ∀ z ∈ gs, holds rs stream init z)
    (fit : FrontFit f (literals es) (s fr,s lv) ends) :
    ∃ t : (Store M (Fin 12)), LineRun es s t ∧ Abstract rs stream init dict mark index unused b t ∧ (t fr,t lv) = ends := by
  induction es generalizing a s gs with
  | nil =>
    simp [check] at checked
    obtain ⟨rfl,rfl⟩ := checked
    cases fit
    exact ⟨_,.nil,al,rfl⟩
  | cons e es ih =>
    cases h : update e a with
    | none => simp [check,h] at checked
    | some pair =>
      obtain ⟨pre,c⟩ := pair
      cases k : check es c with
      | none => simp [check,h,k] at checked
      | some pair =>
        obtain ⟨post,d⟩ := pair
        simp [check,h,k] at checked
        obtain ⟨rfl,rfl⟩ := checked
        obtain ⟨m,first,alm,rest⟩ := one reading al h (fun z hz => valid z (List.mem_append_left _ hz)) fit
        obtain ⟨t,tail,alt,ends⟩ := ih alm k (fun z hz => valid z (List.mem_append_right _ hz)) rest
        exact ⟨_,.cons first tail,alt,ends⟩

theorem run_selected (s : (Store M (Fin 12))) (clean : Scratch s) (pending : s goal = 0) (f : Fin 4 → M)
    (afterA residual suffixWord : M) (c : Enumeration.Choice) (dict : InternalDictionary.Choice (s dc) f afterA)
    (select : Physical.select afterA (s pl) = (c,residual))
    (left : s fr = emitVector (Physical.readWord f c.sides.1) suffixWord)
    (right : s lv = emitVector (Physical.readWord f c.sides.2) suffixWord) :
    ∃ t : (Store M (Fin 12)), (code tree).Runs .normal s.code t.code ∧ Scratch t ∧ t pl = residual ∧
      t fr = suffixWord ∧ t lv = suffixWord ∧ t gues = s gues ∧ t np = s np ∧ t 11 = s 11 := by
  obtain ⟨rs,reading,ha⟩ := dictionaryExists _ _ _ dict
  have gates := select_gates rs (s pl) (s tmp)
  rw [ha,select] at gates
  have state : Abstract rs (s pl) (s tmp) (s dc) (s gues) (s np) (s 11) Search.RowPaths.start s :=
    ⟨clean,rfl,rfl,pending,rfl,rfl,rfl,rfl⟩
  obtain ⟨cert,same,levels⟩ := certificate c
  have fit := fitRow f c suffixWord
  rw [←left,←right] at fit
  obtain ⟨t,line,alt,fronts⟩ := all reading state cert (same ▸ gates.1) fit
  obtain ⟨lastLeft,lastRight⟩ := Prod.mk.inj fronts
  exact ⟨t,realizeTree (walks c) line,alt.clean,alt.queue.trans (levels ▸ gates.2),
    lastLeft,lastRight,alt.marker,alt.origin,alt.spare⟩

end I3_276.ModelSearch
