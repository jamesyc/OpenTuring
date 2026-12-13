module
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.SetTheory.Graphs.TruthRelation
public import OpenTuring.SetTheory.Graphs.ModelEnvelope

open OpenTuring.Logic.Membership
@[expose] public section

open OpenTuring.SetTheory.Graphs (pair_components_in)

namespace OpenTuring.SetTheory.Graph

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.FirstOrder

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "memRel" => (fun x y : V => x ∈ y)

noncomputable def truthAmbient (w D : V) : V :=
  TransitiveClosure.transClosure ({w,D,℘ (syntaxBound w),℘ (w ×ˢ D)} : V)

theorem truthAmbient_transitive (w D : V) : IsTransitive (truthAmbient w D) := by
  unfold truthAmbient
  infer_instance

theorem truthAmbient_parameters (w D : V) :
    w ∈ truthAmbient w D ∧ D ∈ truthAmbient w D ∧
      ℘ (syntaxBound w) ∈ truthAmbient w D ∧ ℘ (w ×ˢ D) ∈ truthAmbient w D := by
  exact ⟨TransitiveClosure.self_subset_transClosure _ (by simp),
    TransitiveClosure.self_subset_transClosure _ (by simp),
    TransitiveClosure.self_subset_transClosure _ (by simp),
    TransitiveClosure.self_subset_transClosure _ (by simp)⟩

structure TruthRelationMap (w D j : V) : Prop where
  map : RelationalSelfMap (truthAmbient w D) 7 (truthPredicate w D) j
  omega : OpenTuring.SetTheory.Arithmetic.Omega (fun x y : V => x ∈ y) w

namespace TruthRelationMap

variable {w D j : V} (h : TruthRelationMap w D j)
include h

private theorem move_payload (tag : Fin 8) (x y : Fin 6 → V)
    (reads : ∀ i, ⟨x i,y i⟩ₖ ∈ j) (truth : truthRelations w D tag (tupleCode x)) :
    truthRelations w D tag (tupleCode y) := by
  have tags (i : Fin 8) : (relationTag i.val : V) ∈ truthAmbient w D :=
    (truthAmbient_transitive w D).transitive w (truthAmbient_parameters w D).1 _
      ((zfContext (V := V)).numeral_in_omega h.omega i.val)
  exact h.map.preserves_tagged tags tag x y (fun i => (mem_of_mem_functions h.map.function (reads i)).1)
    truth reads

private theorem fixed_distinguished : ⟨D,D⟩ₖ ∈ j := by
  obtain ⟨d,hd,_⟩ := exists_unique_of_mem_function h.map.function D (truthAmbient_parameters w D).2.1
  have eq : d = D := by
    simpa [truthRelations] using h.move_payload 3 (fun _ => D) (fun _ => d)
      (fun _ => hd) (by simp [truthRelations])
  exact eq ▸ hd

private theorem fixed_naturals : ∀ n ∈ w, ⟨n,n⟩ₖ ∈ j := by
  have wEq := (Arithmetic.omega_iff w).mp h.omega
  intro n hn
  apply naturalNumber_induction (fun x => ⟨x,x⟩ₖ ∈ j) (by definability) _ _ n (wEq ▸ hn)
  · have zeroW : (0 : V) ∈ w := wEq.symm ▸ zero_mem_ω
    have zeroN := (truthAmbient_transitive w D).transitive w (truthAmbient_parameters w D).1 _ zeroW
    obtain ⟨y,hy,_⟩ := exists_unique_of_mem_function h.map.function 0 zeroN
    have eq : y = 0 := by
      simpa [truthRelations] using h.move_payload 0 (fun _ => 0) (fun _ => y)
        (fun _ => hy) (by simp [truthRelations])
    exact eq ▸ hy
  · intro x hx fixed
    have nextW : succ x ∈ w := wEq.symm ▸ ω_succ_closed hx
    have nextN := (truthAmbient_transitive w D).transitive w (truthAmbient_parameters w D).1 _ nextW
    obtain ⟨y,hy,_⟩ := exists_unique_of_mem_function h.map.function (succ x) nextN
    have eq : y = succ x := by
      simpa [truthRelations] using
        h.move_payload 1 ![x,succ x,x,x,x,x] ![x,y,x,x,x,x]
          (fun i => by fin_cases i <;> simp_all) (by simp [truthRelations])
    exact eq ▸ hy

private theorem preserves_pair (x y p u v q : V)
    (hx : ⟨x,u⟩ₖ ∈ j) (hy : ⟨y,v⟩ₖ ∈ j) (hp : ⟨p,q⟩ₖ ∈ j)
    (same : p = ⟨x,y⟩ₖ) : q = ⟨u,v⟩ₖ := by
  simpa [truthRelations] using h.move_payload 2 ![x,y,p,x,x,x] ![u,v,q,u,u,u]
    (fun i => by fin_cases i <;> simp_all) (by simpa [truthRelations] using same)

private theorem fixes_pair {x y : V} (hx : ⟨x,x⟩ₖ ∈ j) (hy : ⟨y,y⟩ₖ ∈ j)
    (inside : ⟨x,y⟩ₖ ∈ truthAmbient w D) : ⟨⟨x,y⟩ₖ,⟨x,y⟩ₖ⟩ₖ ∈ j := by
  obtain ⟨p,hp,_⟩ := exists_unique_of_mem_function h.map.function _ inside
  exact (h.preserves_pair x y _ x y p hx hy hp rfl) ▸ hp

private theorem fixes_rows {a c r : V} (code : Internal.SyntaxCode memRel w a c r) :
    ⟨r,r⟩ₖ ∈ j := by
  have tN := truthAmbient_transitive w D
  have rN := tN.transitive _ (truthAmbient_parameters w D).2.2.1 r
    (mem_power_iff.mpr (syntax_subset h.omega code))
  obtain ⟨r',read,_⟩ := exists_unique_of_mem_function h.map.function r rN
  have ha := h.fixed_naturals a code.1
  have hc := h.fixed_naturals c code.2.1
  have imageCode : Internal.SyntaxCode memRel w a c r' := by
    simpa [truthRelations] using h.move_payload 4 ![a,c,r,a,a,a] ![a,c,r',a,a,a]
      (fun i => by fin_cases i <;> simp_all) (by simpa [truthRelations] using code)
  have exactRow (i : V) (hi : i ∈ c) : ∃ row,
      OpenTuring.SetTheory.Arithmetic.At memRel r i row ∧ OpenTuring.SetTheory.Arithmetic.At memRel r' i row := by
    obtain ⟨tag,x,y,⟨row,ops,atRow,tagPair,argsPair⟩,hx,hy,valid⟩ := code.2.2.2.2 i hi
    have tagW : tag ∈ w := by
      rcases valid with ⟨kind,_⟩ | ⟨kind,_⟩ | ⟨kind,_⟩ | ⟨kind,_⟩ | ⟨kind,_⟩
      all_goals
        exact ((zfContext (V := V)).numeral_def _ _ |>.mp kind).symm ▸
          (zfContext (V := V)).numeral_in_omega h.omega _
    have entry := (Arithmetic.at_iff r i row).mp atRow
    have pairN := tN.transitive r rN _ entry
    have rowN := (pair_components_in tN pairN).2
    have rowEq := (Arithmetic.orderedPair_iff tag ops row).mp tagPair
    have opsEq := (Arithmetic.orderedPair_iff x y ops).mp argsPair
    have opsN := (pair_components_in tN (rowEq ▸ rowN)).2
    have fixedOps : ⟨ops,ops⟩ₖ ∈ j := by
      rw [opsEq]
      exact h.fixes_pair (h.fixed_naturals x hx) (h.fixed_naturals y hy) (opsEq ▸ opsN)
    have fixedRow : ⟨row,row⟩ₖ ∈ j := by
      rw [rowEq]
      exact h.fixes_pair (h.fixed_naturals tag tagW) fixedOps (rowEq ▸ rowN)
    have iW := ((zfContext (V := V)).omega_ordinal h.omega).transitive c code.2.1 i hi
    have fixedEntry := h.fixes_pair (h.fixed_naturals i iW) fixedRow pairN
    exact ⟨row,atRow,(Arithmetic.at_iff r' i row).mpr
      (h.map.member _ _ _ _ fixedEntry read entry)⟩
  have same : r = r' := by
    apply (zfContext (V := V)).function_ext code.2.2.2.1 imageCode.2.2.2.1
    intro i y hi
    obtain ⟨row,hL,hR⟩ := exactRow i hi
    obtain ⟨_,_,oneL⟩ := code.2.2.2.1.1 i hi
    obtain ⟨_,_,oneR⟩ := imageCode.2.2.2.1.1 i hi
    exact ⟨fun read => ((oneL y read).trans (oneL row hL).symm).symm ▸ hR,
      fun read => ((oneR y read).trans (oneR row hR).symm).symm ▸ hL⟩
  exact same.symm ▸ read

theorem toTruthMap : TruthMap w D (truthAmbient w D) j := by
  have tN := truthAmbient_transitive w D
  refine ⟨tN,(truthAmbient_parameters w D).2.1,h.omega,h.map.function,h.map.member,
    h.fixed_distinguished,h.fixed_naturals,?_ ,h.preserves_pair,?_,?_,?_⟩
  · intro a c r code
    exact h.fixes_rows code
  · intro a M f aNat sub typed
    exact tN.transitive _ (truthAmbient_parameters w D).2.2.2 _ (mem_power_iff.mpr
      (assignment_subset h.omega aNat sub typed))
  · intro a M f f' aNat _ fixed read typed
    have ha := h.fixed_naturals a aNat
    simpa [truthRelations] using h.move_payload 5 ![a,a,a,M,a,f] ![a,a,a,M,a,f']
      (fun i => by fin_cases i <;> simp_all) (by simpa [truthRelations] using typed)
  · intro a c r M i f f' code _ hi fixed read _ _
    have ha := h.fixed_naturals a code.1
    have hc := h.fixed_naturals c code.2.1
    have hr := h.fixes_rows code
    have iW := ((zfContext (V := V)).omega_ordinal h.omega).transitive c code.2.1 i hi
    have hI := h.fixed_naturals i iW
    have mapped : ∀ z : Fin 6, ⟨(![a,c,r,M,i,f] : Fin 6 → V) z,
        (![a,c,r,M,i,f'] : Fin 6 → V) z⟩ₖ ∈ j := by
      intro z
      fin_cases z <;> simp_all
    constructor
    · intro yes
      simpa [truthRelations] using h.move_payload 6 _ _ mapped
        (by simpa [truthRelations] using yes)
    · intro yes
      by_contra no
      have against : ¬ RowSatisfies a c r M i f' := by
        simpa [truthRelations] using h.move_payload 7 _ _ mapped
          (by simpa [truthRelations] using no)
      exact against yes

end TruthRelationMap

theorem RelationalSelfMap.toTruthMap {w D j : V}
    (map : RelationalSelfMap (truthAmbient w D) 7 (truthPredicate w D) j)
    (omega : OpenTuring.SetTheory.Arithmetic.Omega (fun x y : V => x ∈ y) w) :
    TruthMap w D (truthAmbient w D) j :=
  (⟨map,omega⟩ : TruthRelationMap w D j).toTruthMap

end OpenTuring.SetTheory.Graph
