module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Backward

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

set_option maxHeartbeats 450000 in
/-- Pointed DC chooses a root at each internal time while following the
successive preimages of the prescribed target parameter. The admissible
factor relation can require agreement on a coded sequence of arguments. -/
theorem choose_backward_roots_ordered {F C B : V} (member : B ∈ C)
    (factor : V → V) (defFactor : ℒₛₑₜ-function₁[V] factor)
    (admissible : V → V → Prop) (defined : ℒₛₑₜ-relation[V] admissible)
    (before : V → V → Prop) (definedBefore : ℒₛₑₜ-relation[V] before)
    (dc : OpenTuring.SetTheory.Choice.PointedDC V)
    (start : ∃ e ∈ F, admissible 0 e ∧ ∃ a ∈ C, value (factor e) a = B)
    (supply : ∀ n ∈ (ω : V), ∀ e ∈ F, admissible n e → ∀ b ∈ C,
      ∃ f ∈ F, admissible (SetTheory.succ n) f ∧ before e f ∧ ∃ a ∈ C, value (factor f) a = b) :
    ∃ roots past, znth past 0 = B ∧ ∀ n ∈ (ω : V), znth roots n ∈ F ∧ admissible n (znth roots n) ∧
      znth past n ∈ C ∧ value (factor (znth roots n)) (znth past (SetTheory.succ n)) = znth past n ∧
      before (znth roots n) (znth roots (SetTheory.succ n)) := by
  let pack (n e a b : V) : V := ⟨⟨n,e⟩ₖ,⟨a,b⟩ₖ⟩ₖ
  let time (p : V) := kpair.π₁ (kpair.π₁ p)
  let item (p : V) := kpair.π₂ (kpair.π₁ p)
  let first (p : V) := kpair.π₁ (kpair.π₂ p)
  let last (p : V) := kpair.π₂ (kpair.π₂ p)
  let ok (p : V) := admissible (time p) (item p) ∧ value (factor (item p)) (last p) = first p
  have defOk : ℒₛₑₜ-predicate[V] ok := by unfold ok time item last first; definability
  let T := sep (((ω : V) ×ˢ F) ×ˢ (C ×ˢ C)) ok defOk
  have build {n e a b : V} (hn : n ∈ (ω : V)) (he : e ∈ F) (ha : a ∈ C) (hb : b ∈ C)
      (law : admissible n e) (edge : value (factor e) b = a) : pack n e a b ∈ T := by
    refine mem_sep_iff.mpr ⟨mem_prod_iff.mpr ⟨_,mem_prod_iff.mpr ⟨n,hn,e,he,rfl⟩,_,mem_prod_iff.mpr ⟨a,ha,b,hb,rfl⟩,rfl⟩,?_⟩
    simpa only [ok,time,item,last,first,pack,kpair.π₁_kpair,kpair.π₂_kpair] using (And.intro law edge)
  have fields {p : V} (hp : p ∈ T) : time p ∈ (ω : V) ∧ item p ∈ F ∧ first p ∈ C ∧ last p ∈ C ∧ ok p := by
    obtain ⟨dom,valid⟩ := (mem_sep_iff.mp hp : p ∈ ((ω : V) ×ˢ F) ×ˢ (C ×ˢ C) ∧ ok p)
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_prod_iff.mp dom
    obtain ⟨n,hn,e,he,rfl⟩ := mem_prod_iff.mp hu
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod_iff.mp hv
    exact ⟨by simpa only [time,kpair.π₁_kpair] using hn,by simpa only [item,kpair.π₁_kpair,kpair.π₂_kpair] using he,
      by simpa only [first,kpair.π₁_kpair,kpair.π₂_kpair] using ha,by simpa only [last,kpair.π₂_kpair] using hb,valid⟩
  let next (p q : V) := time q = SetTheory.succ (time p) ∧ first q = last p ∧ before (item p) (item q)
  let E := boundedRelationGraph T T next (by unfold next time first last item; definability)
  obtain ⟨e,he,good,b,hb,atB⟩ := start
  have serial (p : V) (hp : p ∈ T) : ∃ q ∈ T, (⟨p,q⟩ₖ : V) ∈ E := by
    have bounds := fields hp
    have hn := ω_succ_closed bounds.1
    obtain ⟨f,hf,proper,grow,c,hc,edge⟩ :=
      supply _ bounds.1 _ bounds.2.1 bounds.2.2.2.2.1 _ bounds.2.2.2.1
    have there := build hn hf bounds.2.2.2.1 hc proper edge
    exact ⟨_,there,boundedRelationGraph_reads.mpr ⟨hp,there,by
      simpa only [next,time,first,item,pack,kpair.π₁_kpair,kpair.π₂_kpair,true_and] using grow⟩⟩
  obtain ⟨s,fn,begin,steps⟩ := dc E T _ (fun _ hp => (mem_boundedRelationGraph.mp hp).1)
    (build zero_mem_ω he member hb good atB) serial
  let row (n : V) := value s n
  have inside (n : V) (hn : n ∈ (ω : V)) : row n ∈ T := (mem_of_mem_functions fn (function_value_entry fn hn)).2
  letI := IsFunction.of_mem fn
  have initial : row 0 = pack 0 e B b := value_of_entry begin
  have advance (n : V) (hn : n ∈ (ω : V)) : next (row n) (row (SetTheory.succ n)) :=
    (boundedRelationGraph_reads.mp (steps n hn _ _ (function_value_entry fn hn) (function_value_entry fn (ω_succ_closed hn)))).2.2
  have clock : ∀ n ∈ (ω : V), time (row n) = n := by
    apply naturalNumber_induction (fun n => time (row n) = n) (by unfold time row; definability)
    · simp only [initial,time,pack,kpair.π₁_kpair]
    · intro n hn ih
      exact (advance n hn).1.trans (congrArg SetTheory.succ ih)
  have rowDef : ℒₛₑₜ-function₁[V] row := DefinableFunction₂.comp (F := value) (DefinableFunction.const s) (DefinableFunction.projection 0)
  have itemDef : ℒₛₑₜ-function₁[V] (fun n => item (row n)) :=
    DefinableFunction₁.comp (F := kpair.π₂) (DefinableFunction₁.comp (F := kpair.π₁) rowDef)
  have pastDef : ℒₛₑₜ-function₁[V] (fun n => first (row n)) :=
    DefinableFunction₁.comp (F := kpair.π₁) (DefinableFunction₁.comp (F := kpair.π₂) rowDef)
  obtain ⟨roots,_,_,rootAt⟩ := sequence_of_natural_function _ itemDef
  obtain ⟨past,_,_,pastAt⟩ := sequence_of_natural_function _ pastDef
  refine ⟨roots,past,by simp only [pastAt 0 zero_mem_ω,initial,first,pack,kpair.π₁_kpair,kpair.π₂_kpair],fun n hn => ?_⟩
  have bounds := fields (inside n hn)
  rw [rootAt n hn,rootAt _ (ω_succ_closed hn),pastAt n hn,pastAt _ (ω_succ_closed hn),(advance n hn).2.1]
  exact ⟨bounds.2.1,(congrArg (fun q => admissible q (item (row n))) (clock n hn)).mp bounds.2.2.2.2.1,
    bounds.2.2.1,bounds.2.2.2.2.2,(advance n hn).2.2⟩

theorem choose_backward_roots {F C B : V} (member : B ∈ C)
    (factor : V → V) (defFactor : ℒₛₑₜ-function₁[V] factor)
    (admissible : V → V → Prop) (defined : ℒₛₑₜ-relation[V] admissible)
    (dc : OpenTuring.SetTheory.Choice.PointedDC V)
    (supply : ∀ n ∈ (ω : V), ∀ b ∈ C, ∃ e ∈ F, admissible n e ∧ ∃ a ∈ C, value (factor e) a = b) :
    ∃ roots past, znth past 0 = B ∧ ∀ n ∈ (ω : V), znth roots n ∈ F ∧ admissible n (znth roots n) ∧
      znth past n ∈ C ∧ value (factor (znth roots n)) (znth past (SetTheory.succ n)) = znth past n := by
  obtain ⟨roots,past,initial,rows⟩ := choose_backward_roots_ordered member factor defFactor admissible defined
    (fun _ _ => True) (by definability) dc (supply 0 zero_mem_ω B member) (fun n hn _ _ _ b hb => by
    obtain ⟨e,he,law,a,ha,edge⟩ := supply _ (ω_succ_closed hn) b hb
    exact ⟨e,he,law,trivial,a,ha,edge⟩)
  exact ⟨roots,past,initial,fun n hn => ⟨(rows n hn).1,(rows n hn).2.1,(rows n hn).2.2.1,(rows n hn).2.2.2.1⟩⟩

/-- A countable family of definable nonempty sets has one set sequence
of selections by the same pointed-DC recursion. -/
theorem choose_natural_family {F : V} (admissible : V → V → Prop)
    (defined : ℒₛₑₜ-relation[V] admissible) (dc : OpenTuring.SetTheory.Choice.PointedDC V)
    (supply : ∀ n ∈ (ω : V), ∃ e ∈ F, admissible n e) :
    ∃ selections, ∀ n ∈ (ω : V), znth selections n ∈ F ∧ admissible n (znth selections n) := by
  let C : V := {∅}
  let j := SetTheory.identity C
  have empty : (∅ : V) ∈ C := mem_singleton_iff.mpr rfl
  have fixed : value j (∅ : V) = ∅ := value_of_entry (kpair_mem_identity_iff.mpr ⟨empty,rfl⟩)
  obtain ⟨rows,_,_,read⟩ := choose_backward_roots empty (fun _ => j) (DefinableFunction.const j)
    admissible defined dc (fun n hn b hb => by
      obtain ⟨e,he,law⟩ := supply n hn
      have eq : b = ∅ := mem_singleton_iff.mp hb
      exact ⟨e,he,law,∅,empty,fixed.trans eq.symm⟩)
  exact ⟨rows,fun n hn => ⟨(read n hn).1,(read n hn).2.1⟩⟩

end OpenTuring.Theory.I0.Iteration.InverseReflection
