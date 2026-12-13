module
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.ResidualRows
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.ResidualThread

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing.Iteration
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Rank (cumulativeLevel)
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]
variable {cuts widths ranks : V} {height a i b α : Ordinal V}
variable (h : History cuts widths ranks height.val) (nonzero : (∅ : V) ∉ cuts)
local notation "S" => posets h.graph
local notation "O" => orders h.graph
local notation "P[" i "]" => limitPoset S cuts i
local notation "R[" i "]" => limitOrder S O cuts i

include nonzero in
/-- Over a row generic containing the selected prefixes, the residual
mixture is a valid collapse condition and extends every selected row. -/
theorem History.residual_row_union (ai : a ≤ i) (ib : i < b) (bh : b ≤ height)
    (pos : ∀ k ∈ b.val, (∅ : V) ∈ value widths k)
    (base : OrderLaws (P[a.val]) (R[a.val]) (topThread a.val))
    (row : OrderLaws (P[i.val]) (R[i.val]) (topThread i.val))
    (H : GroundGeneric (P[a.val]) (Refines (R[a.val])))
    (K : GroundGeneric (P[i.val]) (Refines (R[i.val])))
    (projection : PrefixFilter a.val K H)
    {D guard s family : V} (guardIn : guard ∈ P[a.val]) (guardOn : H.holds guard)
    (sub : D ⊆ P[b.val] ×ˢ P[a.val])
    (entries : ∀ p q : V, (⟨p,q⟩ₖ : V) ∈ D ↔ p ∈ P[b.val] ∧ q ∈ P[a.val] ∧
      Refines (R[a.val]) q guard ∧
        ForcesBelow (P[a.val]) (R[a.val]) q (.mem 0 1 : Formula 2) ![checkName (topThread a.val) p,family])
    (sequence : letI := generic_extension_zf base.2.1 H base.1 base.2.2.1 base.2.2.2
      let f := check base.2.1 H base.1 (topThread a.val)
      let N := genericNameModel base.2.1 H base.1
      N.val s ∈ f (P[b.val]) ^ f α.val ∧ N.val family = range (N.val s))
    (active : ∀ p ∈ P[b.val],
      check base.2.1 H base.1 (topThread a.val) p ∈ (genericNameModel base.2.1 H base.1).val family →
      K.holds (p ↾ i.val))
    (compares : ∀ p ∈ P[b.val], ∀ q ∈ P[b.val],
      check base.2.1 H base.1 (topThread a.val) p ∈ (genericNameModel base.2.1 H base.1).val family →
      check base.2.1 H base.1 (topThread a.val) q ∈ (genericNameModel base.2.1 H base.1).val family →
        (∀ G : GroundGeneric (P[b.val]) (Refines (R[b.val])), PrefixFilter a.val G H → G.holds p → G.holds q) ∨
        (∀ G : GroundGeneric (P[b.val]) (Refines (R[b.val])), PrefixFilter a.val G H → G.holds q → G.holds p))
    (widthOrdinal : IsOrdinal (value widths i.val))
    (room : letI := generic_extension_zf row.2.1 K row.1 row.2.2.1 row.2.2.2
      let j := checkEmbedding row.2.1 K row.1 row.2.2.1 row.2.2.2
      AdmitsUnions (j.map_ordinal _ widthOrdinal).toOrdinal (j.map_ordinal _ α.ordinal).toOrdinal) :
    letI := generic_extension_zf row.2.1 K row.1 row.2.2.1 row.2.2.2
    let f := check row.2.1 K row.1 (topThread i.val)
    let N := genericNameModel row.2.1 K row.1
    let v := N.val (residualName S O cuts widths ranks a.val D i.val)
    v ∈ levy (f (value widths i.val)) (cumulativeLevel (f (value ranks i.val))) ∧
      ∀ p ∈ P[b.val],
        check base.2.1 H base.1 (topThread a.val) p ∈ (genericNameModel base.2.1 H base.1).val family →
        N.val (value p i.val) ⊆ v := by
  letI := generic_extension_zf base.2.1 H base.1 base.2.2.1 base.2.2.2
  letI := generic_extension_zf row.2.1 K row.1 row.2.2.1 row.2.2.2
  let M := GenericExtension row.2.1 K row.1
  let j := checkEmbedding row.2.1 K row.1 row.2.2.1 row.2.2.2
  let k := checkEmbedding base.2.1 H base.1 base.2.2.1 base.2.2.2
  let N := genericNameModel row.2.1 K row.1
  let B := genericNameModel base.2.1 H base.1
  let γ := (j.map_ordinal _ widthOrdinal).toOrdinal
  let β := (j.map_ordinal _ α.ordinal).toOrdinal
  let X := cumulativeLevel (j.toEmbedding (value ranks i.val))
  let A := rankLevyName (P[i.val]) (R[i.val]) (topThread i.val) (value widths i.val) (value ranks i.val)
  let pool := ℘ (nameEntries (P[i.val]) A)
  let F := residualColumn (topThread a.val) D i.val
  let π := restrictionGraph (P[i.val]) a.val
  have pf : π ∈ P[a.val] ^ P[i.val] := restrictionGraph_function ai
  have proj (q : V) : H.holds q ↔ q ∈ P[a.val] ∧ ∃ p, K.holds p ∧ Refines (R[a.val]) (value π p) q :=
    (projection q).trans (and_congr_right fun _ => exists_congr fun p =>
      and_congr_right fun hp => by rw [restrictionGraph_reads (K.condition _ hp)])
  obtain ⟨filter,filterReads⟩ := projected_filter_set row.2.1 K row.1 row.2.2.1 row.2.2.2 pf H proj
  let e := intermediateEmbedding base.2.1 H base.1 j filterReads
  have agrees (z : V) : e.toEmbedding (k.toEmbedding z) = j.toEmbedding z :=
    intermediateEmbedding_check base.2.1 H base.1 base.2.2.1 base.2.2.2 j filterReads z
  have step : value S i.val = successorPoset (P[i.val]) (R[i.val]) A :=
    (h.levy_row (bh i.val ib)).1
  have legal (p : V) (hp : p ∈ P[b.val]) :
      (⟨p ↾ i.val,value p i.val⟩ₖ : V) ∈ successorPoset (P[i.val]) (R[i.val]) A :=
    step ▸ (mem_limit.mp hp).legal i.val ib
  have pooled (p : V) (hp : p ∈ P[b.val]) : value p i.val ∈ pool :=
    ((successorPoset_reads _ _ _ _ _).mp (legal p hp)).2.1
  have named : N.val A = levy γ.val X :=
    rank_levy_name row.2.1 row.1 row.2.2.1 row.2.2.2 _ _ K
  have valueMem (p : V) (hp : p ∈ P[b.val]) (pOn : K.holds (p ↾ i.val)) : N.val (value p i.val) ∈ levy γ.val X := by
    rw [← named]
    simpa only [kpair.π₁_kpair,kpair.π₂_kpair] using
      successor_value_mem row.2.1 row.1 K (legal p hp) (by simpa only [kpair.π₁_kpair] using pOn)
  let selected (p : V) := k.toEmbedding p ∈ B.val family
  have selects (n : V) : k.toEmbedding n ∈ B.val F ↔ ∃ p ∈ P[b.val], selected p ∧ n = value p i.val := by
    have reads := residualColumn_reads base.2.1 base.1 sub entries guardIn H i.val (k.toEmbedding n)
    exact reads.trans ⟨fun ⟨_,p,hp,yes,eq⟩ => ⟨p,hp,yes,k.toEmbedding.injective eq⟩,
      fun ⟨p,hp,yes,eq⟩ => ⟨guardOn,p,hp,yes,congrArg k.toEmbedding eq⟩⟩
  let label (p : V) := value p i.val
  have labelDef : ℒₛₑₜ-function₁[V] label := by unfold label; definability
  let column := functionGraphOver P[b.val] label labelDef
  have columnFn : column ∈ pool ^ P[b.val] := functionGraphOver_function _ _ _ _ pooled
  have columnRead (p n : V) : (⟨p,n⟩ₖ : V) ∈ column ↔ p ∈ P[b.val] ∧ n = value p i.val :=
    ⟨fun hp => let found := (functionGraphOver_apply _ _ _ _ _).mp hp; ⟨found.1,found.2⟩,
      fun hp => (functionGraphOver_apply _ _ _ _ _).mpr hp⟩
  obtain ⟨g,fn,read⟩ := evaluate_prefix_column row.2.1 row.1 K row.2.2.1 row.2.2.2 e k agrees sequence.1 columnFn
  have domainEq : e.toEmbedding (k.toEmbedding α.val) = β.val := agrees α.val
  have listed (p : V) : selected p ↔ k.toEmbedding p ∈ range (B.val s) := by
    change k.toEmbedding p ∈ B.val family ↔ _
    rw [sequence.2]
  have index (x : M) : x ∈ range g ↔ ∃ p ∈ P[b.val], selected p ∧ x = N.val (value p i.val) := by
    constructor
    · intro hit
      obtain ⟨u,edge⟩ := mem_range_iff.mp hit
      obtain ⟨t,ht,p,hp,n,hn,_,eq,ts,cn⟩ := (read u x).mp edge
      exact ⟨p,hp,(listed p).mpr (mem_range_of_kpair_mem ts),eq.trans (congrArg N.val ((columnRead p n).mp cn).2)⟩
    · rintro ⟨p,hp,sel,rfl⟩
      obtain ⟨t,ts⟩ := mem_range_iff.mp ((listed p).mp sel)
      exact mem_range_of_kpair_mem ((read _ _).mpr ⟨t,(mem_of_mem_functions sequence.1 ts).1,p,hp,_,pooled p hp,
        rfl,rfl,ts,(columnRead _ _).mpr ⟨hp,rfl⟩⟩)
  have typed : g ∈ levy γ.val X ^ β.val := by
    rw [← domainEq]
    apply mem_function_of_mem_function_of_subset (mem_function_range_of_mem_function fn)
    intro v hv
    obtain ⟨p,hp,sel,rfl⟩ := (index v).mp hv
    exact valueMem p hp (active p hp sel)
  have indexed (x : M) : x ∈ range g ↔ ∃ n ∈ pool, k.toEmbedding n ∈ B.val F ∧ x = N.val n := by
    rw [index]
    exact ⟨fun ⟨p,hp,sel,eq⟩ => ⟨_,pooled p hp,(selects _).mpr ⟨p,hp,sel,rfl⟩,eq⟩,
      fun ⟨n,hn,sel,eq⟩ => by obtain ⟨p,hp,on,rfl⟩ := (selects n).mp sel; exact ⟨p,hp,on,eq⟩⟩
  letI := IsFunction.of_mem typed
  have compatible (u : M) (hu : u ∈ β.val) (v : M) (hv : v ∈ β.val) (x y z : M)
      (one : (⟨x,y⟩ₖ : M) ∈ value g u) (two : (⟨x,z⟩ₖ : M) ∈ value g v) : y = z := by
    obtain ⟨p,hp,sp,eqp⟩ := (index _).mp (mem_range_of_kpair_mem (function_value_entry typed hu))
    obtain ⟨q,hq,sq,eqq⟩ := (index _).mp (mem_range_of_kpair_mem (function_value_entry typed hv))
    have pVal : (⟨x,y⟩ₖ : M) ∈ N.val (value p i.val) := eqp ▸ one
    have qVal : (⟨x,z⟩ₖ : M) ∈ N.val (value q i.val) := eqq ▸ two
    have compat (r t : V) (hr : r ∈ P[b.val]) (ht : t ∈ P[b.val]) (sr : selected r)
        (cmp : ∀ G : GroundGeneric (P[b.val]) (Refines (R[b.val])), PrefixFilter a.val G H → G.holds r → G.holds t) :=
      h.compatible_rows nonzero bh pos ib K hr ht (active r hr sr)
        (fun G hi => cmp G (h.prefix_filter_trans nonzero ai ib.le bh pos hi projection))
    rcases compares p hp q hq sp sq with forward | backward
    · obtain ⟨r,hr,on,pr,qr⟩ := compat p q hp hq sp forward
      exact IsFunction.unique (hf := (mem_levy.mp (valueMem r hr on)).2.1) (pr _ pVal) (qr _ qVal)
    · obtain ⟨r,hr,on,qr,pr⟩ := compat q p hq hp sq backward
      exact IsFunction.unique (hf := (mem_levy.mp (valueMem r hr on)).2.1) (pr _ pVal) (qr _ qVal)
  have result := conditionalUnion_levy (one := topThread a.val) row.2.1 row.1 K base.2.1 base.1 H pf
    (fun _ hp _ hq pq => restrictionGraph_mono ai hp hq pq) proj row.2.2.1 row.2.2.2 A F γ β X g room typed indexed compatible
  exact ⟨result.1,fun p hp on => result.2 _ (pooled p hp) ((selects _).mpr ⟨p,hp,on,rfl⟩)⟩

end OpenTuring.SetTheory.Forcing.Iteration
