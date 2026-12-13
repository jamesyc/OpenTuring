module
public import OpenTuring.Theory.I0.Iteration.Ultrapower.ClassMap
public import OpenTuring.Theory.I0.Iteration.Limit.LimitDiagonal

public section

open OpenTuring.SetTheory.Classes (RelativeConstructible class_mem)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
open OpenTuring.SetTheory.Classes (ConstructiblePoint basePoint class_zf)

namespace OpenTuring.Theory.I0.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.RelativeHierarchy


variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

@[expose] def EventuallyOnOmega (P : V → Prop) : Prop :=
  ∃ n ∈ (ω : V), ∀ i ∈ (ω : V), n ⊆ i → P i

theorem EventuallyOnOmega.and {P Q : V → Prop} (left : EventuallyOnOmega P) (right : EventuallyOnOmega Q) :
    EventuallyOnOmega (fun i => P i ∧ Q i) := by
  obtain ⟨l,hl,first⟩ := left
  obtain ⟨r,hr,second⟩ := right
  obtain ⟨n,hn,ln,rn⟩ := common_time hl hr
  exact ⟨n,hn,fun i hi later => ⟨first i hi (subset_trans ln later),second i hi (subset_trans rn later)⟩⟩

theorem EventuallyOnOmega.witness {P : V → Prop} (h : EventuallyOnOmega P) : ∃ i ∈ (ω : V), P i := by
  obtain ⟨i,hi,holds⟩ := h
  exact ⟨i,hi,holds i hi (subset_refl i)⟩

theorem EventuallyOnOmega.mono {P Q : V → Prop} (h : EventuallyOnOmega P)
    (imp : ∀ i ∈ (ω : V), P i → Q i) : EventuallyOnOmega Q := by
  obtain ⟨n,hn,reads⟩ := h
  exact ⟨n,hn,fun i hi later => imp i hi (reads i hi later)⟩

private def tailNextDef : SetTheorySemisentence 2 :=
  “f g. ∃ N, !isω N ∧ ∃ n ∈ N, ∀ m ∈ N, !isSubsetOf n m → ∃ u x,
    !succ.dfn u m ∧ !znth.dfn x g m ∧ !znth.dfn x f u”

private theorem tailNext_defines : ℒₛₑₜ-relation[V] (fun f g => EventuallyOnOmega (fun m => znth g m = znth f (SetTheory.succ m))) via tailNextDef :=
  .mk fun v => by simp [tailNextDef,EventuallyOnOmega,ω.defined.iff,Subset.defined_isSubsetOf.iff,succ.defined.iff,
    znth.defined.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

@[expose] def InnerDiagonal (C seed x y : V) : Prop :=
  ∃ c d f g, InnerHullTrace C seed c f ∧ InnerHullTrace C seed d g ∧ InnerLimitValue C seed c x ∧
    InnerLimitValue C seed d y ∧ EventuallyOnOmega (fun i => znth g i = znth f (SetTheory.succ i))

def innerDiagonalDef : SetTheorySemisentence 4 :=
  “C seed x y. ∃ c d f g, !innerHullTraceDef C seed c f ∧ !innerHullTraceDef C seed d g ∧ !innerLimitValueDef C seed c x ∧
    !innerLimitValueDef C seed d y ∧ !tailNextDef f g”

theorem innerDiagonal_defines : ℒₛₑₜ-relation₄[V] InnerDiagonal via innerDiagonalDef :=
  .mk fun v => by simp [innerDiagonalDef,InnerDiagonal,innerHullTrace_defines.iff,innerLimitValue_defines.iff,
    tailNext_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

private theorem tailNext_absolute {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (f g : ConstructiblePoint X) :
    EventuallyOnOmega (fun i => znth g i = znth f (SetTheory.succ i)) ↔
      EventuallyOnOmega (fun i => znth g.val i = znth f.val (SetTheory.succ i)) := by
  let Point := ConstructiblePoint X
  have valAt (m : Point) (hm : m ∈ (ω : Point)) :
      znth g m = znth f (SetTheory.succ m) ↔ znth g.val m.val = znth f.val (SetTheory.succ m.val) := by
    rw [Subtype.ext_iff,class_znth_val,class_znth_val,TransitiveClass.succ_val]
  have lift (i : V) (hi : i ∈ (ω : V)) : ∃ m : Point, m.val = i ∧ m ∈ (ω : Point) := by
    have hit : i ∈ (ω : Point).val := ((TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem)).symm ▸ hi
    exact ⟨⟨i,class_mem (ω : Point).property hit⟩,rfl,hit⟩
  constructor
  · rintro ⟨n,hn,after⟩
    refine ⟨n.val,(TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem) ▸ (show n.val ∈ (ω : Point).val from hn),fun i hi later => ?_⟩
    obtain ⟨m,rfl,hm⟩ := lift i hi
    exact (valAt m hm).mp (after m hm ((TransitiveClass.subset_iff n m).mpr later))
  · rintro ⟨i,hi,after⟩
    obtain ⟨n,rfl,hn⟩ := lift i hi
    refine ⟨n,hn,fun m hm later => (valAt m hm).mpr ?_⟩
    exact after m.val ((TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem) ▸ (show m.val ∈ (ω : Point).val from hm)) ((TransitiveClass.subset_iff n m).mp later)

section Iteration
variable {height κ W X U graph history square : V}
variable (w : Witness height κ W X U graph) (closed : OpenTuring.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
variable (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
variable (start : znth history 0 = (⟨U,graph⟩ₖ : V))
variable (each : ∀ i ∈ (ω : V), IterationState height W X (znth history i) ∧ Advances X (znth history i) (znth history (SetTheory.succ i)))
include w closed clock pairs onto start each

private theorem Witness.trace_eventually_follows (code f : ConstructiblePoint X) :
    letI := class_zf X
    InnerHullTrace (basePoint X) (⟨graph,w.proper⟩ : ConstructiblePoint X) code f →
    EventuallyOnOmega (fun i => MapAt X (kpair.π₁ (znth history i)) (znth f.val i) (znth f.val (SetTheory.succ i))) := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  intro record
  obtain ⟨a,s,n,x,maps,_,ord,support,hn,_,diagram,functions,run⟩ := record
  obtain ⟨cut,bound,reads⟩ := w.ordinal_hull_diagram_eventually_exact closed clock pairs onto start each a s maps ord
    support.1 support.2.1 support.2.2 diagram
  have time : n.val ∈ (ω : V) := (TransitiveClass.omega_val (P := RelativeConstructible X) TransitiveClass.ContainsOmega.omega_mem) ▸ (show n.val ∈ (ω : Point).val from hn)
  obtain ⟨c,hc,nc,sc⟩ := common_time time bound
  have raw := run.ambient_of_tail functions
  refine ⟨c,hc,fun i hi after => ?_⟩
  have restriction := reads i hi (subset_trans sc after)
  letI := IsFunction.of_mem restriction.1
  obtain ⟨v,_,edge⟩ := exists_of_mem_function restriction.1 (znth f.val i) (raw.value_mem hi)
  change MapAt X (kpair.π₁ (znth history i)) (znth f.val i) (znth f.val (SetTheory.succ i))
  rw [raw.after i hi (subset_trans nc after),OpenTuring.SetTheory.Graphs.value_of_entry edge]
  exact (restriction.map_iff (raw.value_mem hi)).mpr edge

private theorem Witness.trace_eventually_reads (c f x : ConstructiblePoint X) :
    letI := class_zf X
    let seed : ConstructiblePoint X := ⟨graph,w.proper⟩
    InnerHullTrace (basePoint X) seed c f → InnerLimitValue (basePoint X) seed c x →
    EventuallyOnOmega (fun i => LimitValueAt X history i (znth f.val i) x.val) := by
  letI := class_zf X
  let seed : ConstructiblePoint X := ⟨graph,w.proper⟩
  dsimp only
  intro record reads
  obtain ⟨p,_,tail⟩ := w.inner_trace_represents closed clock pairs onto start each c f record
  have rep := (traceCorresponds_iff seed c p).mpr ⟨f,record,tail⟩
  have val := (w.inner_value_iff closed clock pairs onto start each c x rep).mp reads
  obtain ⟨cut,hc,atTime⟩ := tail
  exact ⟨cut,hc,fun i hi late => ⟨p,atTime i hi late,val⟩⟩

omit start in
private theorem Witness.component_value_injective {n a b x : V} (hn : n ∈ (ω : V))
    (ha : LimitValueAt X history n a x) (hb : LimitValueAt X history n b x) : a = b := by
  have src {v : V} (hit : LimitValueAt X history n v x) : RelativeConstructible X v := by
    obtain ⟨_,h,_⟩ := hit
    simpa only [kpair.π₂_kpair] using h.2.nodes.1.2.2
  let u : ConstructiblePoint X := ⟨a,src ha⟩
  let v : ConstructiblePoint X := ⟨b,src hb⟩
  obtain ⟨j,graph,elementary⟩ := w.first_limit_elementary closed clock pairs onto each hn
  have eq : j u = j v := Subtype.ext (((graph u x).mp ha).symm.trans ((graph v x).mp hb))
  have test := elementary (.eq 0 1 : OpenTuring.FirstOrder.MembershipFragment.Formula 2) ![u,v]
  change u = v ↔ j u = j v at test
  exact congrArg Subtype.val (test.mpr eq)

/-- The diagonal action has the same first-order definition inside the
constructible model from each initial seed. Late values of the output
trace are the next values of the input trace. -/
theorem Witness.inner_diagonal_iff (x y : ConstructiblePoint X) :
    letI := class_zf X
    InnerDiagonal (basePoint X) (⟨graph,w.proper⟩ : ConstructiblePoint X) x y ↔ DiagonalAt X history x.val y.val := by
  letI := class_zf X
  let Point := ConstructiblePoint X
  let C := basePoint X
  let seed : Point := ⟨graph,w.proper⟩
  constructor
  · rintro ⟨c,d,f,g,fr,gr,fx,gy,shift⟩
    have left := w.trace_eventually_reads closed clock pairs onto start each c f x fr fx
    have right := w.trace_eventually_reads closed clock pairs onto start each d g y gr gy
    have edges := w.trace_eventually_follows closed clock pairs onto start each c f fr
    obtain ⟨m,hm,⟨lx,ry⟩,next,eq⟩ := ((left.and right).and (edges.and ((tailNext_absolute f g).mp shift))).witness
    exact ⟨m,hm,_,_,lx,eq.symm ▸ next,ry⟩
  · rintro ⟨n,hn,a,b,l,edge,r⟩
    have known {p u : V} (h : LimitValueAt X history n p u) : AmbientCollapsed X history u := by
      obtain ⟨q,_,value⟩ := h
      exact ⟨q,value⟩
    have representation (u : Point) (h : AmbientCollapsed X history u.val) : InnerLimitModel C seed u := by
      obtain ⟨v,eq,represented⟩ := (w.inner_limit_model_iff closed clock pairs onto each start u.val).mp h
      exact (show v = u from Subtype.ext eq) ▸ represented
    obtain ⟨c,f,fr,fx⟩ := representation x (known l)
    obtain ⟨d,g,gr,gy⟩ := representation y (known r)
    have left := w.trace_eventually_reads closed clock pairs onto start each c f x fr fx
    have right := w.trace_eventually_reads closed clock pairs onto start each d g y gr gy
    have follows := w.trace_eventually_follows closed clock pairs onto start each c f fr
    have after : EventuallyOnOmega (fun m => n ⊆ m) := ⟨n,hn,fun _ _ h => h⟩
    refine ⟨c,d,f,g,fr,gr,fx,gy,(tailNext_absolute f g).mpr ?_⟩
    apply ((left.and right).and (follows.and after)).mono
    intro m hm data
    obtain ⟨u,v,lu,uv,rv⟩ := w.diagonal_at_later closed clock pairs onto each hn l edge r m hm data.2.2
    have ux := w.component_value_injective closed clock pairs onto each hm lu data.1.1
    have vy := w.component_value_injective closed clock pairs onto each hm rv data.1.2
    obtain ⟨_,lr,_⟩ := data.1.1
    have src : RelativeConstructible X (znth f.val m) := by simpa only [kpair.π₂_kpair] using lr.2.nodes.1.2.2
    let p : Point := ⟨_,src⟩
    have j := (each m hm).1.2.choose_spec
    have mapped := ux ▸ uv
    exact vy.symm.trans ((j.classMap_value p v mapped).symm.trans (j.classMap_value p _ data.2.1))

end Iteration
end OpenTuring.Theory.I0.Iteration
