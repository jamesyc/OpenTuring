module
public import OpenTuring.Theory.I0.ReverseRank

/-! Cumulative-rank traces for locating a moved ordinal in a coded rank map. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Rank (level_in_level cumulativeLevel cumulativeLevel_defined cumulativeLevel_mono mem_cumulativeLevel)

namespace OpenTuring.Theory.I0

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes OpenTuring.SetTheory.Rank

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def StageTrace (g h W : V) : Prop :=
  (∀ i ∈ h, ∃ a ∈ W, ⟨i,a⟩ₖ ∈ g) ∧
    (∀ i ∈ h, ∀ a ∈ W, ⟨i,a⟩ₖ ∈ g → ∀ z,
      z ∈ a ↔ ∃ k ∈ i, ∃ b ∈ W, ⟨k,b⟩ₖ ∈ g ∧ z ⊆ b)

private theorem trace_correct (γ : Ordinal V) {g W : V} (trace : StageTrace g γ.val W) :
    ∀ i ∈ γ.val, ∀ a ∈ W, ⟨i,a⟩ₖ ∈ g → a = cumulativeLevel i := by
  let P (i : V) := i ∈ γ.val → ∀ a ∈ W, ⟨i,a⟩ₖ ∈ g → a = cumulativeLevel i
  have defined : ℒₛₑₜ-predicate[V] P := by
    have level := cumulativeLevel_defined (V := V)
    unfold P
    definability
  have all : ∀ i : Ordinal V, P i := by
    apply transfinite_induction P defined
    intro i earlier hi a ha edge
    apply mem_ext_iff.mpr
    intro z
    rw [trace.2 i hi a ha edge z, mem_cumulativeLevel i]
    have below (k : V) (hk : k ∈ i.val) : k ∈ γ.val := γ.ordinal.toIsTransitive.transitive i.val hi k hk
    have correct (k : V) (hk : k ∈ i.val) (b : V) (hb : b ∈ W) (atB : ⟨k,b⟩ₖ ∈ g) :
        b = cumulativeLevel k := earlier (IsOrdinal.of_mem hk).toOrdinal hk (below k hk) b hb atB
    constructor
    · rintro ⟨k, hk, b, hb, atB, bound⟩
      exact ⟨k, hk, correct k hk b hb atB ▸ bound⟩
    · rintro ⟨k, hk, bound⟩
      obtain ⟨b, hb, atB⟩ := trace.1 k (below k hk)
      exact ⟨k, hk, b, hb, atB, (correct k hk b hb atB).symm ▸ bound⟩
  intro i hi
  exact all (IsOrdinal.of_mem hi).toOrdinal hi

def rankGraphPair : SetTheorySemisentence 3 :=
  “p x y. ∃ s ∈ p, ∃ t ∈ p, x ∈ s ∧ x ∈ t ∧ y ∈ t ∧
    (∀ a ∈ s, a = x) ∧ (∀ a ∈ t, a = x ∨ a = y) ∧ (∀ u ∈ p, u = s ∨ u = t)”

def rankGraphEntry : SetTheorySemisentence 3 := “g i a. ∃ p ∈ g, !rankGraphPair p i a”

private theorem stage_pair_read {D : V} (tr : IsTransitive D) (p x y : StagePoint D) :
    rankGraphPair.Evalb ![p,x,y] ↔ p.val = ⟨x.val,y.val⟩ₖ := by
  have law : rankGraphPair.Evalb ![p,x,y] ↔ ∃ s : StagePoint D, s.val ∈ p.val ∧ ∃ t : StagePoint D, t.val ∈ p.val ∧
      x.val ∈ s.val ∧ x.val ∈ t.val ∧ y.val ∈ t.val ∧
      (∀ a : StagePoint D, a.val ∈ s.val → a.val = x.val) ∧
      (∀ a : StagePoint D, a.val ∈ t.val → a.val = x.val ∨ a.val = y.val) ∧
      (∀ u : StagePoint D, u.val ∈ p.val → u.val = s.val ∨ u.val = t.val) := by
    simp [rankGraphPair, -Subtype.forall, -Subtype.exists, Subtype.ext_iff]
    rfl
  rw [law]
  let member (a : StagePoint D) (x : V) (hx : x ∈ a.val) : StagePoint D :=
    ⟨x, tr.transitive _ a.property x hx⟩
  constructor
  · rintro ⟨s,hs,t,ht,xs,xt,yt,onlyS,onlyT,onlyP⟩
    have single : s.val = {x.val} := mem_ext_iff.mpr fun z =>
      ⟨fun hz => mem_singleton_iff.mpr (onlyS (member s z hz) hz),
        fun hz => (mem_singleton_iff.mp hz).symm ▸ xs⟩
    have pair : t.val = {x.val,y.val} := mem_ext_iff.mpr fun z => by
      rw [mem_insert, mem_singleton_iff]
      exact ⟨fun hz => onlyT (member t z hz) hz, fun hz => hz.elim (· ▸ xt) (· ▸ yt)⟩
    have out : p.val = {s.val,t.val} := mem_ext_iff.mpr fun z => by
      rw [mem_insert, mem_singleton_iff]
      exact ⟨fun hz => onlyP (member p z hz) hz, fun hz => hz.elim (· ▸ hs) (· ▸ ht)⟩
    exact out.trans (by rw [single,pair]; rfl)
  · intro eq
    let s := member p {x.val} (by rw [eq]; simp [kpair])
    let t := member p {x.val,y.val} (by rw [eq]; simp [kpair])
    refine ⟨s,?_,t,?_,?_,?_,?_,?_,?_,?_⟩
    · change {x.val} ∈ p.val
      rw [eq]
      simp [kpair]
    · change {x.val,y.val} ∈ p.val
      rw [eq]
      simp [kpair]
    · change x.val ∈ ({x.val} : V)
      simp
    · change x.val ∈ ({x.val,y.val} : V)
      simp
    · change y.val ∈ ({x.val,y.val} : V)
      simp
    · intro a ha
      exact mem_singleton_iff.mp ha
    · intro a ha
      exact (mem_insert.mp ha).imp id mem_singleton_iff.mp
    · intro u hu
      rw [eq] at hu
      exact (mem_insert.mp hu).imp id mem_singleton_iff.mp

theorem rankGraphEntry_eval {D : V} (tr : IsTransitive D) (g i a : StagePoint D) :
    rankGraphEntry.Evalb ![g,i,a] ↔ ⟨i.val,a.val⟩ₖ ∈ g.val := by
  have law : rankGraphEntry.Evalb ![g,i,a] ↔
      ∃ p : StagePoint D, p.val ∈ g.val ∧ p.val = ⟨i.val,a.val⟩ₖ := by
    simp [rankGraphEntry, stage_pair_read tr, -Subtype.exists]
    rfl
  exact law.trans ⟨fun ⟨p,h,r⟩ => r ▸ h, fun h => ⟨⟨_,tr.transitive _ g.property _ h⟩,h,rfl⟩⟩

private def traceSentence : SetTheorySemisentence 3 :=
  “g h W. (∀ i ∈ h, ∃ a ∈ W, !rankGraphEntry g i a) ∧
    (∀ i ∈ h, ∀ a ∈ W, !rankGraphEntry g i a → ∀ z,
      z ∈ a ↔ ∃ k ∈ i, ∃ b ∈ W, !rankGraphEntry g k b ∧ ∀ u ∈ z, u ∈ b)”

private theorem trace_eval {D : V} (transitive : IsTransitive D) (g h W : StagePoint D)
    (subsets : ∀ b ∈ W.val, ∀ z : V, z ⊆ b → z ∈ D) :
    traceSentence.Evalb ![g,h,W] ↔ StageTrace g.val h.val W.val := by
  have eval : traceSentence.Evalb ![g, h, W] ↔
      (∀ i : StagePoint D, i.val ∈ h.val → ∃ a : StagePoint D, a.val ∈ W.val ∧ (⟨i.val, a.val⟩ₖ : V) ∈ g.val) ∧
      (∀ i : StagePoint D, i.val ∈ h.val → ∀ a : StagePoint D, a.val ∈ W.val → (⟨i.val, a.val⟩ₖ : V) ∈ g.val →
        ∀ z : StagePoint D, z.val ∈ a.val ↔ ∃ k : StagePoint D, k.val ∈ i.val ∧ ∃ b : StagePoint D,
          b.val ∈ W.val ∧ (⟨k.val, b.val⟩ₖ : V) ∈ g.val ∧
            ∀ u : StagePoint D, u.val ∈ z.val → u.val ∈ b.val) := by
    simp [traceSentence, rankGraphEntry_eval transitive, -Subtype.forall, -Subtype.exists]
    rfl
  rw [eval]
  let memberPoint (a : StagePoint D) (x : V) (hx : x ∈ a.val) : StagePoint D := ⟨x, transitive.transitive _ a.property _ hx⟩
  constructor
  · rintro ⟨total, recurrent⟩
    refine ⟨fun i hi => ?_, fun i hi a ha edge z => ?_⟩
    · obtain ⟨a, inside, pair⟩ := total (memberPoint h i hi) hi
      exact ⟨a.val, inside, pair⟩
    let ip := memberPoint h i hi
    let ap := memberPoint W a ha
    constructor
    · intro hz
      let zp := memberPoint ap z hz
      obtain ⟨k, hk, b, hb, atB, bound⟩ := (recurrent ip hi ap ha edge zp).mp hz
      exact ⟨k.val, hk, b.val, hb, atB, fun u hu => bound (memberPoint zp u hu) hu⟩
    · rintro ⟨k, hk, b, hb, atB, bound⟩
      exact (recurrent ip hi ap ha edge ⟨z, subsets b hb z bound⟩).mpr
        ⟨memberPoint ip k hk, hk, memberPoint W b hb, hb, atB, fun u => bound u.val⟩
  · rintro ⟨total, recurrent⟩
    refine ⟨fun i hi => ?_, fun i hi a ha edge z => ?_⟩
    · obtain ⟨a, ha, pair⟩ := total i.val hi
      exact ⟨memberPoint W a ha, ha, pair⟩
    have recurrence := recurrent i.val hi a.val ha edge z.val
    constructor
    · intro hz
      obtain ⟨k, hk, b, hb, atB, bound⟩ := recurrence.mp hz
      exact ⟨memberPoint i k hk, hk, memberPoint W b hb, hb, atB, fun u => bound u.val⟩
    · rintro ⟨k, hk, b, hb, atB, bound⟩
      exact recurrence.mpr ⟨k.val, hk, b.val, hb, atB, fun u hu => bound (memberPoint z u hu) hu⟩


/-- A rank map sends each lower cumulative level to the level at the
image ordinal. A single internally coded trace carries all the levels. -/
theorem rank_graph_preserves_levels (γ : Ordinal V) (closed : ∀ α < γ, α.succ < γ) {g : V}
    (fn : g ∈ cumulativeLevel γ.succ.succ.val ^ cumulativeLevel γ.succ.succ.val)
    (elementary : PreservesSatisfaction (cumulativeLevel γ.succ.succ.val) (cumulativeLevel γ.succ.succ.val) g)
    {i j : V} (hi : i ∈ γ.val) (hj : j ∈ γ.val) (entry : ⟨i,j⟩ₖ ∈ g) :
    ⟨cumulativeLevel i,cumulativeLevel j⟩ₖ ∈ g := by
  let W := cumulativeLevel γ.val
  let X := cumulativeLevel γ.succ.val
  let D := cumulativeLevel γ.succ.succ.val
  have tr : IsTransitive D := OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ
  have xShape : X = ℘ W := OpenTuring.SetTheory.Rank.level_succ γ
  have dShape : D = ℘ X := OpenTuring.SetTheory.Rank.level_succ γ.succ
  have xd : X ⊆ D := cumulativeLevel_mono (le_of_lt γ.succ.lt_succ)
  let trace := sep W (fun p => ∃ k ∈ γ.val, p = ⟨k,cumulativeLevel k⟩ₖ) (by
    have levels := cumulativeLevel_defined (V := V)
    definability)
  have read (k a : V) : ⟨k,a⟩ₖ ∈ trace ↔ k ∈ γ.val ∧ a = cumulativeLevel k := by
    rw [mem_sep_iff]
    constructor
    · rintro ⟨_,l,hl,pair⟩
      obtain ⟨rfl,rfl⟩ := kpair_inj pair
      exact ⟨hl,rfl⟩
    · rintro ⟨hk,rfl⟩
      exact ⟨kpair_mem_level closed (OpenTuring.SetTheory.Rank.ordinal_subset_level γ _ hk) (level_in_level γ hk),k,hk,rfl⟩
  have initial : StageTrace trace γ.val W := by
    refine ⟨fun k hk => ⟨_,level_in_level γ hk,(read _ _).mpr ⟨hk,rfl⟩⟩, ?_⟩
    intro k hk a _ ha z
    have members : z ∈ cumulativeLevel k ↔ ∃ l ∈ k, z ⊆ cumulativeLevel l :=
      mem_cumulativeLevel (IsOrdinal.of_mem hk).toOrdinal
    rw [(read _ _).mp ha |>.2, members]
    have earlier (l : V) (hl : l ∈ k) := γ.ordinal.toIsTransitive.transitive k hk l hl
    exact ⟨fun ⟨l,hl,inc⟩ => ⟨l,hl,_,level_in_level γ (earlier l hl),(read _ _).mpr ⟨earlier l hl,rfl⟩,inc⟩,
      fun ⟨l,hl,b,_,atB,inc⟩ => ⟨l,hl,((read l b).mp atB).2 ▸ inc⟩⟩
  let c : StagePoint D := ⟨X,dShape.symm ▸ mem_power_iff.mpr (subset_refl X)⟩
  let w : StagePoint D := ⟨W,xd _ (xShape.symm ▸ mem_power_iff.mpr (subset_refl W))⟩
  have union : W = ⋃ˢ X := by rw [xShape,union_powerset]
  have fixedW := graphMap_fixes_union tr fn elementary w c union
    (graphMap_fixes_previous_level γ fn elementary c.property)
  obtain ⟨heightIn,heightEdge⟩ := rank_graph_fixes_height γ fn elementary
  let h : StagePoint D := ⟨γ.val, xd _ heightIn⟩
  have fixedH : graphMap fn h = h := Subtype.ext
    ((exists_unique_of_mem_function fn h.val h.property).unique (graphMap_entry fn h) heightEdge)
  let t : StagePoint D := ⟨trace, xd _ (xShape.symm ▸ mem_power_iff.mpr
    fun _ edge => (mem_sep_iff.mp edge).1)⟩
  have subsets (b : V) (hb : b ∈ w.val) (z : V) (inc : z ⊆ b) : z ∈ D :=
    xd z (xShape.symm ▸ mem_power_iff.mpr (subset_trans inc ((OpenTuring.SetTheory.Rank.level_transitive γ).transitive b hb)))
  have transported := (graphMap_elementary fn elementary traceSentence ![t,h,w]).mp
    ((trace_eval tr t h w subsets).mpr initial)
  have arguments : graphMap fn ∘ (![t,h,w] : Fin 3 → StagePoint D) = ![graphMap fn t,h,w] := by
    rw [Matrix.fun_eq_vec_three (graphMap fn ∘ _)]
    change ![graphMap fn t,graphMap fn h,graphMap fn w] = _
    rw [fixedH,fixedW]
  rw [arguments] at transported
  have sound := trace_correct γ ((trace_eval tr _ h w subsets).mp transported)
  let a : StagePoint D := ⟨i,tr.transitive _ h.property _ hi⟩
  let b : StagePoint D := ⟨cumulativeLevel i,tr.transitive W w.property _ (level_in_level γ hi)⟩
  have iam : (graphMap fn a).val = j :=
    (exists_unique_of_mem_function fn a.val a.property).unique (graphMap_entry fn a) entry
  have out := (graphMap_elementary fn elementary rankGraphEntry ![t,a,b]).mp
    ((rankGraphEntry_eval tr t a b).mpr ((read _ _).mpr ⟨hi,rfl⟩))
  have args : graphMap fn ∘ (![t,a,b] : Fin 3 → StagePoint D) =
      ![graphMap fn t,graphMap fn a,graphMap fn b] := by
    rw [Matrix.fun_eq_vec_three (graphMap fn ∘ _)]
    rfl
  rw [args,rankGraphEntry_eval tr,iam] at out
  have memLaw := graphMap_elementary fn elementary “x w. x ∈ w” ![b,w]
  change b.val ∈ w.val ↔ (graphMap fn b).val ∈ (graphMap fn w).val at memLaw
  have bW := memLaw.mp (level_in_level γ hi)
  rw [fixedW] at bW
  have result := graphMap_entry fn b
  rw [sound _ hj _ bW out] at result
  exact result


private theorem fixed_subset {D g : V} (tr : IsTransitive D) (fn : g ∈ D ^ D)
    (elementary : PreservesSatisfaction D D g) (a p : StagePoint D)
    (af : ⟨a.val,a.val⟩ₖ ∈ g) (all : ∀ x ∈ a.val, ⟨x,x⟩ₖ ∈ g)
    (included : p.val ⊆ a.val) : ⟨p.val,p.val⟩ₖ ∈ g := by
  let f := graphMap fn
  have fixed : f a = a := Subtype.ext
    ((exists_unique_of_mem_function fn a.val a.property).unique (graphMap_entry fn a) af)
  let form : SetTheorySemisentence 2 := “p a. ∀ x ∈ p, x ∈ a”
  have semantics (p a : StagePoint D) : form.Evalb ![p,a] ↔ p.val ⊆ a.val := by
    simp [form, subset_def, -Subtype.forall]
    exact ⟨fun h x hx => h ⟨x,tr.transitive _ p.property _ hx⟩ hx, fun h x => h x.val⟩
  have law := graphMap_elementary fn elementary form ![p,a]
  have args : graphMap fn ∘ (![p,a] : Fin 2 → StagePoint D) = ![f p,a] := by
    rw [Matrix.fun_eq_vec_two (graphMap fn ∘ _)]
    exact congrArg (fun x => ![f p,x]) fixed
  rw [args,semantics,semantics] at law
  have fit := law.mp included
  have equal : (f p).val = p.val := by
    apply mem_ext_iff.mpr
    intro x
    have reflects (hx : x ∈ a.val) : x ∈ p.val ↔ x ∈ (f p).val := by
      let q : StagePoint D := ⟨x,tr.transitive _ a.property _ hx⟩
      have qf : (f q).val = x :=
        (exists_unique_of_mem_function fn x q.property).unique (graphMap_entry fn q) (all x hx)
      have test := graphMap_elementary fn elementary “q p. q ∈ p” ![q,p]
      change x ∈ p.val ↔ (f q).val ∈ (f p).val at test
      rwa [qf] at test
    exact ⟨fun hx => (reflects (fit x hx)).mpr hx, fun hx => (reflects (included x hx)).mp hx⟩
  have entry := graphMap_entry fn p
  change ⟨p.val,(f p).val⟩ₖ ∈ g at entry
  rwa [equal] at entry

/-- A coded rank map fixing all ordinals below a bound fixes every
element of the corresponding level by internal transfinite induction. -/
theorem rank_graph_fixes_below (γ : Ordinal V) (closed : ∀ α < γ, α.succ < γ) {g : V}
    (fn : g ∈ cumulativeLevel γ.succ.succ.val ^ cumulativeLevel γ.succ.succ.val)
    (elementary : PreservesSatisfaction (cumulativeLevel γ.succ.succ.val) (cumulativeLevel γ.succ.succ.val) g)
    (bound : Ordinal V) (le : bound ≤ γ) (fixed : ∀ k ∈ bound.val, ⟨k,k⟩ₖ ∈ g) :
    ∀ x ∈ cumulativeLevel bound.val, ⟨x,x⟩ₖ ∈ g := by
  let D := cumulativeLevel γ.succ.succ.val
  have tr : IsTransitive D := OpenTuring.SetTheory.Rank.level_transitive γ.succ.succ
  let P (i : V) := i ⊆ bound.val → ∀ x ∈ cumulativeLevel i, ⟨x,x⟩ₖ ∈ g
  have defined : ℒₛₑₜ-predicate[V] P := by
    have levels := cumulativeLevel_defined (V := V)
    unfold P
    definability
  have all : ∀ i : Ordinal V, P i := by
    apply transfinite_induction P defined
    intro i earlier ib x hx
    obtain ⟨k,hk,small⟩ := (mem_cumulativeLevel i).mp hx
    have before := ib k hk
    have kg := le k before
    have wide : cumulativeLevel γ.val ⊆ D :=
      cumulativeLevel_mono (le_of_lt (γ.lt_succ.trans γ.succ.lt_succ))
    let a : StagePoint D := ⟨cumulativeLevel k,wide _ (level_in_level γ kg)⟩
    let p : StagePoint D := ⟨x,wide x (cumulativeLevel_mono (show i ≤ γ from le_trans (show i ≤ bound from ib) le) x hx)⟩
    exact fixed_subset tr fn elementary a p (rank_graph_preserves_levels γ closed fn elementary kg kg (fixed k before))
      (earlier (IsOrdinal.of_mem hk).toOrdinal hk (bound.ordinal.toIsTransitive.transitive k before)) small
  exact all bound (subset_refl _)

/-- The least ordinal moved by a nontrivial double-successor rank map
exists inside the base height. Its minimality is internal to ZF. -/
theorem rank_graph_has_critical (γ : Ordinal V) (closed : ∀ α < γ, α.succ < γ) {g : V}
    (fn : g ∈ cumulativeLevel γ.succ.succ.val ^ cumulativeLevel γ.succ.succ.val)
    (elementary : PreservesSatisfaction (cumulativeLevel γ.succ.succ.val) (cumulativeLevel γ.succ.succ.val) g)
    (moved : ∃ p ∈ cumulativeLevel γ.succ.succ.val, ⟨p,p⟩ₖ ∉ g) :
    ∃ κ : Ordinal V, κ < γ ∧ ⟨κ.val,κ.val⟩ₖ ∉ g ∧ ∀ x ∈ κ.val, ⟨x,x⟩ₖ ∈ g := by
  classical
  let P (a : V) := a ∈ γ.val ∧ ⟨a,a⟩ₖ ∉ g
  have defined : ℒₛₑₜ-predicate[V] P := by unfold P; definability
  have existsMove : ∃ a : Ordinal V, P a := by
    by_contra none
    have allOrdinal (x : V) (hx : x ∈ γ.val) : ⟨x,x⟩ₖ ∈ g := by
      by_contra moved
      exact none ⟨(IsOrdinal.of_mem hx).toOrdinal,hx,moved⟩
    have all := rank_graph_fixes_below γ closed fn elementary γ le_rfl allOrdinal
    obtain ⟨_,_,_,_,⟨p,hp,miss⟩,entry,_⟩ := rank_seed_recovers γ closed fn elementary moved
    exact miss ((entry p hp p).mpr (all p hp))
  obtain ⟨κ,found,least⟩ := exists_minimal P defined existsMove
  refine ⟨κ,found.1,found.2,?_⟩
  intro x hx
  by_contra changes
  exact not_le_of_gt (show (IsOrdinal.of_mem hx).toOrdinal < κ from hx)
    (least (IsOrdinal.of_mem hx).toOrdinal
      ⟨γ.ordinal.toIsTransitive.transitive κ.val found.1 x hx,changes⟩)

end OpenTuring.Theory.I0
