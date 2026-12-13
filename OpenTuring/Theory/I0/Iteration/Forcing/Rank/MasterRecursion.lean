module
public import OpenTuring.SetTheory.Recursion.FoundationIteration
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.MasterBlock
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.ThreadUnion

public section


open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.SetAssignments (at_defines at_iff_mem_kpair)
open OpenTuring.SetTheory.Graphs (atDef)
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- The ground constructs the whole sequence by iterating a definable
operation on a pair of the current index and master thread. -/
theorem master_recursion (steps orders cuts widths ranks graph orbit seed : V) :
    ∃ f : V, f ∈ range f ^ (ω : V) ∧ value f (0 : V) = seed ∧
      ∀ n ∈ (ω : V), value f (SetTheory.succ n) =
        masterThread steps orders cuts widths ranks graph (znth orbit n) (znth orbit (SetTheory.succ n)) (value f n) := by
  let next (z : V) := (⟨SetTheory.succ (kpair.π₁ z),
    masterThread steps orders cuts widths ranks graph (znth orbit (kpair.π₁ z))
      (znth orbit (SetTheory.succ (kpair.π₁ z))) (kpair.π₂ z)⟩ₖ : V)
  have dNext : ℒₛₑₜ-function₁[V] next := by
    have := masterThread_definable steps orders cuts widths ranks graph
    unfold next
    definability
  obtain ⟨r,dR,atZero,atNext⟩ := OpenTuring.SetTheory.Recursion.definable_iteration (⟨(0 : V),seed⟩ₖ : V) next dNext
  let output (n : V) := kpair.π₂ (r n)
  have dOutput : ℒₛₑₜ-function₁[V] output := by unfold output; definability
  have index : ∀ n ∈ (ω : V), kpair.π₁ (r n) = n := by
    apply naturalNumber_induction (fun n => kpair.π₁ (r n) = n) (by definability)
    · rw [atZero,kpair.π₁_kpair]
    · intro n hn ih
      rw [atNext n hn]
      simp only [next,kpair.π₁_kpair,ih]
  let f := functionGraphOver (ω : V) output dOutput
  have edge (n : V) (hn : n ∈ (ω : V)) : (⟨n,output n⟩ₖ : V) ∈ f :=
    (functionGraphOver_apply _ _ _ _ _).mpr ⟨hn,rfl⟩
  have fn : f ∈ range f ^ (ω : V) :=
    functionGraphOver_function _ _ _ _ fun n hn => mem_range_of_kpair_mem (edge n hn)
  letI := IsFunction.of_mem fn
  refine ⟨f,fn,?_,fun n hn => ?_⟩
  · rw [value_of_entry (edge _ zero_mem_ω)]
    simp only [output,atZero,kpair.π₂_kpair]
  · rw [value_of_entry (edge _ (ω_succ_closed hn)),value_of_entry (edge _ hn)]
    change kpair.π₂ (r (SetTheory.succ n)) =
      masterThread steps orders cuts widths ranks graph (znth orbit n) (znth orbit (SetTheory.succ n)) (kpair.π₂ (r n))
    rw [atNext n hn]
    simp only [next,kpair.π₂_kpair,index n hn]

/-- The inverse union of the master blocks is a condition below which
each refinement extends its own image. This uses only the raw
refinement laws of the blocks and the coded cofinal orbit. -/
theorem master_inverse_union {steps orders cuts orbit f : V} (height : Ordinal V)
    (inverse : height.val ∉ cuts) {j : V → V} (elem : OpenTuring.FirstOrder.MembershipFragment.Elementary (· ∈ ·) j)
    (stages : ∀ n ∈ (ω : V), znth orbit n ∈ height.val)
    (cofinal : ∀ x ∈ height.val, ∃ n ∈ (ω : V), x ∈ znth orbit n)
    (mono : ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), n ⊆ m → znth orbit n ⊆ znth orbit m)
    (shift : ∀ n ∈ (ω : V), j (znth orbit n) = znth orbit (SetTheory.succ n))
    (seq : f ∈ range f ^ (ω : V))
    (members : ∀ n ∈ (ω : V), value f n ∈ limitPoset steps cuts (znth orbit n))
    (agrees : ∀ n ∈ (ω : V), ((value f (SetTheory.succ n)) ↾ (znth orbit n)) = value f n)
    (refl : ∀ n ∈ (ω : V), ∀ p ∈ limitPoset steps cuts (znth orbit n),
      Refines (limitOrder steps orders cuts (znth orbit n)) p p)
    (block : ∀ n ∈ (ω : V), ∀ q ∈ limitPoset steps cuts (znth orbit n),
      ∀ r ∈ limitPoset steps cuts (znth orbit (SetTheory.succ n)),
        Refines (limitOrder steps orders cuts (znth orbit (SetTheory.succ n))) r (value f (SetTheory.succ n)) →
        Refines (limitOrder steps orders cuts (znth orbit n)) (r ↾ (znth orbit n)) q →
        Refines (limitOrder steps orders cuts (znth orbit (SetTheory.succ n))) r (j q))
    (moves : ∀ r ∈ limitPoset steps cuts height.val, j r ∈ limitPoset steps cuts height.val) :
    ∃ p ∈ limitPoset steps cuts height.val, ∀ r ∈ limitPoset steps cuts height.val,
      Refines (limitOrder steps orders cuts height.val) r p →
      Refines (limitOrder steps orders cuts height.val) r (j r) := by
  let C (n : V) (hn : n ∈ (ω : V)) := (height.ordinal.of_mem (stages n hn)).toOrdinal
  have dom (n : V) (hn : n ∈ (ω : V)) : domain (value f n) = znth orbit n :=
    (mem_limit.mp (members n hn)).length
  have self (n : V) (hn : n ∈ (ω : V)) : ((value f n) ↾ (znth orbit n)) = value f n := by
    letI := (mem_limit.mp (members n hn)).fn
    exact IsFunction.restrict_eq_self _ _ (subset_of_eq (dom n hn))
  have coherent : ∀ m ∈ (ω : V), ∀ n ∈ SetTheory.succ m, ((value f m) ↾ (znth orbit n)) = value f n := by
    apply naturalNumber_induction (fun m => ∀ n ∈ SetTheory.succ m, ((value f m) ↾ (znth orbit n)) = value f n)
      (by definability)
    · intro n hn
      rcases mem_succ_iff.mp hn with rfl | bad
      · exact self _ zero_mem_ω
      · exact (not_mem_empty bad).elim
    · intro m hm prior n hn
      rcases mem_succ_iff.mp hn with rfl | old
      · exact self _ (ω_succ_closed hm)
      have nω := IsTransitive.ω.transitive _ (ω_succ_closed hm) _ old
      letI : IsOrdinal n := IsOrdinal.nat nω
      letI : IsOrdinal m := IsOrdinal.nat hm
      have nm : n ⊆ m := IsOrdinal.subset_iff.mpr (mem_succ_iff.mp old)
      rw [← restrict_restrict_of_subset (mono n nω m hm nm),agrees m hm]
      exact prior n old
  letI := IsFunction.of_mem seq
  have fromSeq {p : V} (hp : p ∈ range f) : ∃ n ∈ (ω : V), p = value f n := by
    obtain ⟨n,entry⟩ := mem_range_iff.mp hp
    exact ⟨n,(mem_of_mem_functions seq entry).1,(value_of_entry entry).symm⟩
  have imageIn (n : V) (hn : n ∈ (ω : V)) : value f n ∈ range f :=
    mem_range_of_kpair_mem (function_value_entry seq hn)
  have sub (n m : V) (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V)) (nm : n ⊆ m) :
      value f n ⊆ value f m := by
    letI : IsOrdinal n := IsOrdinal.nat hn
    letI : IsOrdinal m := IsOrdinal.nat hm
    have atM : n ∈ SetTheory.succ m := mem_succ_iff.mpr (IsOrdinal.subset_iff.mp nm)
    exact coherent m hm n atM ▸ restrict_subset (value f m) (znth orbit n)
  obtain ⟨pIn,restrictAt⟩ := inverse_union (steps := steps) (pieces := range f) height inverse
    (fun p hp => by obtain ⟨n,hn,rfl⟩ := fromSeq hp; exact ⟨C n hn,(show C n hn < height from stages n hn).le,mem_limit.mp (members n hn)⟩)
    (fun p hp q hq => by
      obtain ⟨n,hn,rfl⟩ := fromSeq hp
      obtain ⟨m,hm,rfl⟩ := fromSeq hq
      rcases le_total (IsOrdinal.nat hn).toOrdinal (IsOrdinal.nat hm).toOrdinal with nm | mn
      · exact ⟨_,hq,sub n m hn hm nm,subset_refl _⟩
      · exact ⟨_,hp,subset_refl _,sub m n hm hn mn⟩)
    (fun x hx => by
      obtain ⟨n,hn,atN⟩ := cofinal x hx
      exact ⟨_,imageIn n hn,(dom n hn).symm ▸ atN⟩)
  let p := ⋃ˢ range f
  refine ⟨p,pIn,fun r hr rp => (limitOrder_reads (mem_limit.mp hr) (mem_limit.mp (moves r hr))).mpr ?_⟩
  intro t ht
  obtain ⟨n,hn,atN⟩ := cofinal t ht
  have sn := ω_succ_closed hn
  let a := C n hn
  let b := C (SetTheory.succ n) sn
  have ab : a ≤ b := mono n hn _ sn (fun x hx => mem_succ_iff.mpr (.inr hx))
  have bh : b ≤ height := (show b < height from stages _ sn).le
  have ri := mem_limit.mpr ((mem_limit.mp hr).restrict bh b.ordinal)
  have ra := mem_limit.mpr ((mem_limit.mp hr).restrict (ab.trans bh) a.ordinal)
  have same : p ↾ b.val = value f (SetTheory.succ n) := by
    have read := restrictAt _ (imageIn _ sn)
    rw [dom _ sn] at read
    exact read
  have rb := restrictionGraph_mono bh hr pIn rp
  rw [restrictionGraph_reads hr,restrictionGraph_reads pIn,same] at rb
  have raa : Refines (limitOrder steps orders cuts a.val) ((r ↾ b.val) ↾ a.val) (r ↾ a.val) := by
    rw [restrict_restrict_of_subset ab]
    exact refl n hn _ ra
  have upper := block n hn _ ra _ ri rb raa
  have imageRestr : j (r ↾ a.val) = (j r) ↾ b.val := by
    have moved := SetTheoryMap.preservesFunction elem restrict.defined ![r,a.val]
    change j (r ↾ a.val) = (j r) ↾ (j (znth orbit n)) at moved
    rw [shift n hn] at moved
    exact moved
  rw [imageRestr] at upper
  have jri := mem_limit.mpr ((mem_limit.mp (moves r hr)).restrict bh b.ordinal)
  have ti : t ∈ b.val := ab t atN
  have atI := (limitOrder_reads (mem_limit.mp ri) (mem_limit.mp jri)).mp upper t ti
  simpa only [coordinate_restrict (mem_limit.mp hr).function bh b.ordinal ti,
    coordinate_restrict (mem_limit.mp (moves r hr)).function bh b.ordinal ti] using atI

private def MasterGuard (P order guard a b graph : V) : Prop :=
  guard ∈ P ∧ ∀ q ∈ P, ∀ r ∈ P, Refines order r guard → Refines order r q →
    Refines order r ((masterImage graph b q) ↾ a)

private def masterGuardDef : SetTheorySemisentence 6 :=
  “P o g a b graph. g ∈ P ∧ ∀ q ∈ P, ∀ r ∈ P, !atDef o r g → !atDef o r q →
    ∃ u v, !masterImageDef u graph b q ∧ !restrict.dfn v u a ∧ !atDef o r v”

private theorem masterGuard_defines :
    Defined (fun v : Fin 6 → V => MasterGuard (v 0) (v 1) (v 2) (v 3) (v 4) (v 5)) masterGuardDef :=
  .mk fun v => by simp [masterGuardDef,MasterGuard,masterImage_defines.iff,restrict.defined.iff,
    Refines,OpenTuring.SetTheory.Coding.SetAssignments.at_defines.iff,at_iff_mem_kpair,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

set_option maxHeartbeats 700000 in
/-- Internal induction assembles the next-block construction at every
index of the model's critical sequence. -/
theorem master_of_orbit_blocks {steps orders cuts widths ranks graph orbit seed : V} (height : Ordinal V)
    (inverse : height.val ∉ cuts) {j : V → V} (elem : OpenTuring.FirstOrder.MembershipFragment.Elementary (· ∈ ·) j)
    (stages : ∀ n ∈ (ω : V), znth orbit n ∈ height.val)
    (cofinal : ∀ x ∈ height.val, ∃ n ∈ (ω : V), x ∈ znth orbit n)
    (mono : ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), n ⊆ m → znth orbit n ⊆ znth orbit m)
    (shift : ∀ n ∈ (ω : V), j (znth orbit n) = znth orbit (SetTheory.succ n))
    (imageRead : ∀ n ∈ (ω : V), ∀ q ∈ limitPoset steps cuts (znth orbit n),
      masterImage graph (znth orbit (SetTheory.succ n)) q = j q)
    (start : seed ∈ limitPoset steps cuts (znth orbit (0 : V)))
    (first : ∀ q ∈ limitPoset steps cuts (znth orbit (0 : V)), ((j q) ↾ (znth orbit (0 : V))) = q)
    (refl : ∀ n ∈ (ω : V), ∀ p ∈ limitPoset steps cuts (znth orbit n), Refines (limitOrder steps orders cuts (znth orbit n)) p p)
    (moves : ∀ r ∈ limitPoset steps cuts height.val, j r ∈ limitPoset steps cuts height.val)
    (next : ∀ n ∈ (ω : V),
      let a := znth orbit n
      let b := znth orbit (SetTheory.succ n)
      let Pa := limitPoset steps cuts a
      let Ra := limitOrder steps orders cuts a
      let Pb := limitPoset steps cuts b
      let Rb := limitOrder steps orders cuts b
      ∀ guard ∈ Pa, (∀ q ∈ Pa, ∀ r ∈ Pa, Refines Ra r guard → Refines Ra r q → Refines Ra r ((j q) ↾ a)) →
        let g := masterThread steps orders cuts widths ranks graph a b guard
        g ∈ Pb ∧ g ↾ a = guard ∧ ∀ q ∈ Pa, ∀ r ∈ Pb, Refines Rb r g →
          Refines Ra (r ↾ a) q → Refines Rb r (j q)) :
    ∃ p ∈ limitPoset steps cuts height.val, ∀ r ∈ limitPoset steps cuts height.val,
      Refines (limitOrder steps orders cuts height.val) r p →
      Refines (limitOrder steps orders cuts height.val) r (j r) := by
  obtain ⟨f,seq,zero,rec⟩ := master_recursion steps orders cuts widths ranks graph orbit seed
  let P (n : V) := limitPoset steps cuts (znth orbit n)
  let R (n : V) := limitOrder steps orders cuts (znth orbit n)
  let good (n : V) := MasterGuard (P n) (R n) (value f n) (znth orbit n) (znth orbit (SetTheory.succ n)) graph
  have defined : ℒₛₑₜ-predicate[V] good := by
    have cut : ℒₛₑₜ-function₁[V] (fun n => znth orbit n) := by definability
    have dp : ℒₛₑₜ-function₁[V] P :=
      DefinableFunction₃.comp (F := limitPoset) (hF := limitPoset_defines.to_definable)
        (DefinableFunction.const steps) (DefinableFunction.const cuts) cut
    have dr : ℒₛₑₜ-function₁[V] R :=
      DefinableFunction₄.comp (F := limitOrder) (hF := limitOrder_defines.to_definable)
        (DefinableFunction.const steps) (DefinableFunction.const orders) (DefinableFunction.const cuts) cut
    let args : Fin 6 → (Fin 1 → V) → V :=
      ![fun e => P (e 0),fun e => R (e 0),fun e => value f (e 0),
        fun e => znth orbit (e 0),fun e => znth orbit (SetTheory.succ (e 0)),fun _ => graph]
    have ds (k : Fin 6) : (ℒₛₑₜ).DefinableFunction (args k) := by
      fin_cases k <;> dsimp [args]
      · exact dp
      · exact dr
      · definability
      · exact cut
      · definability
      · exact DefinableFunction.const graph
    exact Definable.substitution (f := args) masterGuard_defines.to_definable ds
  have raw (n : V) (hn : n ∈ (ω : V)) (ok : good n) :
      ∀ q ∈ P n, ∀ r ∈ P n, Refines (R n) r (value f n) → Refines (R n) r q →
        Refines (R n) r ((j q) ↾ (znth orbit n)) := by
    intro q hq r hr rg rq
    rw [← imageRead n hn q hq]
    exact ok.2 q hq r hr rg rq
  have formed : ∀ n ∈ (ω : V), good n := by
    apply naturalNumber_induction good defined
    · refine ⟨zero.symm ▸ start,fun q hq r hr _ rq => ?_⟩
      rw [imageRead 0 zero_mem_ω q hq,first q hq]
      exact rq
    · intro n hn prev
      let m := SetTheory.succ n
      have hm := ω_succ_closed hn
      have memN := stages n hn
      have memM := stages m hm
      let a := (height.ordinal.of_mem memN).toOrdinal
      let b := (height.ordinal.of_mem memM).toOrdinal
      have ab : a ≤ b := mono n hn m hm (fun x hx => mem_succ_iff.mpr (.inr hx))
      have law := next n hn (value f n) prev.1 (raw n hn prev)
      have stage : value f m ∈ P m := (rec n hn).symm ▸ law.1
      refine ⟨stage,fun q hq r hr rg rq => ?_⟩
      have qInitial : q ↾ a.val ∈ P n := mem_limit.mpr ((mem_limit.mp hq).restrict ab a.ordinal)
      have hr' : r ∈ limitPoset steps cuts b.val := hr
      have hq' : q ∈ limitPoset steps cuts b.val := hq
      have prior := restrictionGraph_mono ab hr' hq' rq
      rw [restrictionGraph_reads (a := a.val) hr',restrictionGraph_reads (a := a.val) hq'] at prior
      have result := law.2.2 _ qInitial r hr ((rec n hn) ▸ rg) prior
      have restrictImage : j (q ↾ a.val) = ((j q) ↾ b.val) := by
        have mapped := SetTheoryMap.preservesFunction elem restrict.defined ![q,a.val]
        change j (q ↾ a.val) = (j q) ↾ (j (znth orbit n)) at mapped
        rw [shift n hn] at mapped
        exact mapped
      rw [imageRead m hm q hq]
      have image : j (q ↾ (znth orbit n)) = ((j q) ↾ (znth orbit (SetTheory.succ n))) := restrictImage
      exact (congrArg (fun x : V => Refines (R (SetTheory.succ n)) r x) image).mp result
  have laws (n : V) (hn : n ∈ (ω : V)) := next n hn (value f n) (formed n hn).1 (raw n hn (formed n hn))
  exact master_inverse_union height inverse elem stages cofinal mono shift seq (fun n hn => (formed n hn).1)
    (fun n hn => by rw [rec n hn]; exact (laws n hn).2.1) refl
    (fun n hn q hq r hr rg rq => (laws n hn).2.2 q hq r hr ((rec n hn) ▸ rg) rq) moves

/-- A generic containing a condition with the master refinement
property is closed under the elementary map. -/
theorem generic_closed_under_master {Q order p : V} {j : V → V}
    (elem : OpenTuring.FirstOrder.MembershipFragment.Elementary (· ∈ ·) j) (fixQ : j Q = Q) (fixOrder : j order = order)
    (raw : ∀ r ∈ Q, Refines order r p → Refines order r (j r))
    (G : GroundGeneric Q (Refines order)) (gp : G.holds p) :
    ∀ q, G.holds q → G.holds (j q) := by
  intro q gq
  obtain ⟨r,gr,rp,rq⟩ := G.directed gp gq
  have jIn (s : V) (hs : s ∈ Q) : j s ∈ Q := fixQ ▸ (elem.mem_iff _ _).mp hs
  have jr := G.weakens gr (jIn r (G.condition _ gr)) (raw r (G.condition _ gr) rp)
  have mapped : j (⟨r,q⟩ₖ : V) = (⟨j r,j q⟩ₖ : V) := SetTheoryMap.preservesFunction elem kpair.defined ![r,q]
  have compatible : (⟨j r,j q⟩ₖ : V) ∈ order := mapped ▸ fixOrder ▸ (elem.mem_iff _ _).mp rq
  exact G.weakens jr (jIn q (G.condition _ gq)) compatible

end OpenTuring.SetTheory.Forcing.Iteration
