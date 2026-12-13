module
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingCofinal
public import OpenTuring.SetTheory.Forcing.Rank.ClosedChoiceHistories

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Choice (compose_onto subset_retraction)
open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.OrdinalChoice
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Coding.SetAssignments (at_iff_mem_kpair)
open OpenTuring.SetTheory.Graphs
open OpenTuring.SetTheory.Forcing.ClosedChoice (restriction_fn restricted_value)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private theorem legal_snoc {Y r f y : V} (α : Ordinal V) (branch : LegalBranch Y r (α : V) f)
    (hy : y ∈ Y) (legal : (⟨f,y⟩ₖ : V) ∈ r) :
    ∃ g, LegalBranch Y r (α.succ : V) g ∧ f ⊆ g := by
  let g := insert (⟨(α : V),y⟩ₖ : V) f
  have dom := domain_eq_of_mem_function branch.1
  letI := IsFunction.of_mem branch.1
  letI : IsFunction g := IsFunction.insert f α.val y (by rw [dom]; exact mem_irrefl _)
  have bounds : range g ⊆ Y := by
    intro z hz
    rcases mem_insert.mp ((show range g = insert y (range f) from range_insert) ▸ hz) with eq | hit
    · exact eq.symm ▸ hy
    · exact range_subset_of_mem_function branch.1 z hit
  have domain' : domain g = (α.succ : V) := by rw [show domain g = insert α.val (domain f) from domain_insert,dom]; rfl
  have fn : g ∈ Y ^ (α.succ : V) := domain' ▸ mem_function_of_mem_function_of_subset (IsFunction.mem_function g) bounds
  refine ⟨g,⟨fn,fun i hi z hit => ?_⟩,fun _ kept => mem_insert.mpr (.inr kept)⟩
  rcases mem_succ_iff.mp hi with rfl | low
  · have last : z = y := IsFunction.unique hit (mem_insert.mpr (.inl rfl) : (⟨α.val,y⟩ₖ : V) ∈ g)
    have same : g ↾ α.val = f := (restrict_insert_kpair_eq_restrict_of_not_mem (mem_irrefl α.val)).trans
      (IsFunction.restrict_eq_self _ _ (dom.symm ▸ subset_refl _))
    simpa only [same,last] using legal
  · have ne : (α : V) ∉ i := fun wrong => mem_asymm low wrong
    have same : g ↾ i = f ↾ i := restrict_insert_kpair_eq_restrict_of_not_mem ne
    have prior : (⟨i,z⟩ₖ : V) ∈ f := (mem_insert.mp hit).resolve_left fun eq => mem_irrefl α.val ((kpair_inj eq).1 ▸ low)
    exact same.symm ▸ branch.2 i low z prior

private def Branch (Y r δ f : V) : Prop := IsOrdinal (domain f) ∧ domain f ⊆ δ ∧ LegalBranch Y r (domain f) f

private theorem branches_defined (Y r δ : V) : ℒₛₑₜ-predicate[V] (Branch Y r δ) := by
  have := legalBranch_definable Y r
  unfold Branch
  definability

private theorem extend_directed_past (δ : Ordinal V) {Y r F : V} (pop : IsNonempty Y)
    (short : ∀ α : Ordinal V, α < δ → HistoryChoiceOn (α : V) Y)
    (total : ∀ i ∈ (δ : V), ∀ f ∈ Y ^ i, ∃ y ∈ Y, (⟨f,y⟩ₖ : V) ∈ r)
    (all : ∀ f ∈ F, Branch Y r (δ : V) f)
    (directed : ∀ f ∈ F, ∀ g ∈ F, ∃ h ∈ F, f ⊆ h ∧ g ⊆ h) {t : V} (target : t ∈ (δ : V)) :
    ∃ g, Branch Y r (δ : V) g ∧ t ∈ domain g ∧ ∀ f ∈ F, f ⊆ g := by
  let lengths := repl domain (by definability) F
  have read (x : V) : x ∈ lengths ↔ ∃ f ∈ F, x = domain f := repl_spec _
  have ord : IsOrdinal (⋃ˢ lengths) := IsOrdinal.sUnion fun x hx => by
    obtain ⟨f,hf,rfl⟩ := (read x).mp hx
    exact (all f hf).1
  let β := ord.toOrdinal
  have below (f : V) (hf : f ∈ F) : domain f ⊆ β.val :=
    fun i hi => mem_sUnion_iff.mpr ⟨_,(read _).mpr ⟨f,hf,rfl⟩,hi⟩
  have covers (i : V) (hi : i ∈ β.val) : ∃ f ∈ F, i ∈ domain f := by
    obtain ⟨z,hz,found⟩ := mem_sUnion_iff.mp hi
    obtain ⟨f,hf,rfl⟩ := (read z).mp hz
    exact ⟨f,hf,found⟩
  have le : β ≤ δ := fun i hi => by
    obtain ⟨f,hf,found⟩ := covers i hi
    exact (all f hf).2.1 i found
  have branch := union_legal_branches β (fun f hf => ⟨(all f hf).1,below f hf,(all f hf).2.2⟩) directed covers
  have included (f : V) (hf : f ∈ F) : f ⊆ ⋃ˢ F := fun x hx => mem_sUnion_iff.mpr ⟨f,hf,hx⟩
  let α := (δ.ordinal.of_mem target).toOrdinal
  rcases lt_or_ge α β with covered | more
  · have eq : domain (⋃ˢ F) = (β : V) := domain_eq_of_mem_function branch.1
    exact ⟨⋃ˢ F,by simpa only [Branch,eq] using And.intro β.ordinal (And.intro (show β.val ⊆ δ.val from le) branch),eq.symm ▸ covered,included⟩
  · obtain ⟨p,pb,eq⟩ := extend_legal_branch more (short α target) pop (fun i hi =>
      total i (δ.ordinal.toIsTransitive.transitive t target i hi)) branch
    obtain ⟨y,hy,selected⟩ := total t target p pb.1
    obtain ⟨g,gb,extendsP⟩ := legal_snoc α pb hy selected
    have len := domain_eq_of_mem_function gb.1
    have endLe : α.succ ≤ δ := by
      intro i hi
      rcases mem_succ_iff.mp hi with rfl | old
      · exact target
      · exact δ.ordinal.toIsTransitive.transitive t target i old
    have first : (⋃ˢ F) ⊆ p := eq ▸ restrict_subset p β.val
    exact ⟨g,by simpa only [Branch,len] using And.intro α.succ.ordinal (And.intro (show α.succ.val ⊆ δ.val from endLe) gb),
      len.symm ▸ mem_succ_self t,fun f hf => subset_trans (included f hf) (subset_trans first extendsP)⟩

private theorem directed_range (α : Ordinal V) {s X : V} (fn : s ∈ X ^ α.val)
    (increases : ∀ i ∈ α.val, ∀ j ∈ i, value s j ⊆ value s i) :
    ∀ f ∈ range s, ∀ g ∈ range s, ∃ u ∈ range s, f ⊆ u ∧ g ⊆ u := by
  intro f hf g hg
  obtain ⟨i,fi⟩ := mem_range_iff.mp hf
  obtain ⟨j,gj⟩ := mem_range_iff.mp hg
  have hi := (mem_of_mem_functions fn fi).1
  have hj := (mem_of_mem_functions fn gj).1
  letI := IsFunction.of_mem fn
  rcases lt_trichotomy (α.ordinal.of_mem hi).toOrdinal (α.ordinal.of_mem hj).toOrdinal with lt | eq | gt
  · exact ⟨g,hg,by simpa only [value_of_entry fi,value_of_entry gj] using increases j hj i lt,subset_refl _⟩
  · have same : i = j := congrArg Ordinal.val eq
    subst j
    exact ⟨f,hf,subset_refl _,(IsFunction.unique gj fi) ▸ subset_refl _⟩
  · exact ⟨f,hf,subset_refl _,by simpa only [value_of_entry fi,value_of_entry gj] using increases i hi j gt⟩

private theorem increasing_requirement (γ s h : V) : ℒₛₑₜ-predicate[V] (fun i =>
    i ∈ γ → value s i ∈ domain (value h i) ∧ ∀ j ∈ i, value h j ⊆ value h i) := by
  definability

theorem choice_at_cofinal_height (γ δ : Ordinal V) {s Y : V} (clock : s ∈ δ.val ^ γ.val)
    (cofinal : ∀ i ∈ δ.val, ∃ n ∈ γ.val, i ⊆ value s n) (dc : HistoryChoice γ.val)
    (short : ∀ α : Ordinal V, α < δ → HistoryChoiceOn α.val Y) : HistoryChoiceOn δ.val Y := by
  intro r pop total
  let B := sep (℘ (δ.val ×ˢ Y)) (Branch Y r δ.val) (branches_defined Y r δ.val)
  have read (b : V) : b ∈ B ↔ Branch Y r δ.val b := by
    constructor
    · exact fun h => (mem_sep_iff.mp h).2
    · intro h
      refine mem_sep_iff.mpr ⟨mem_power_iff.mpr (fun p hp => ?_),h⟩
      obtain ⟨i,hi,y,hy,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function h.2.2.1 p hp)
      exact mem_prod_iff.mpr ⟨i,h.2.1 i hi,y,hy,rfl⟩
  have empty : (∅ : V) ∈ B := by
    apply (read _).mpr
    simp only [Branch,domain_empty,LegalBranch]
    exact ⟨inferInstance,empty_subset _,by simp [mem_function_iff],fun _ h => (not_mem_empty h).elim⟩
  let next (u g : V) := value s (domain u) ∈ domain g ∧ ∀ f ∈ range u, f ⊆ g
  let rule (u g : V) := next u g ∨ ((¬∃ z ∈ B, next u z) ∧ g = ∅)
  have defR : ℒₛₑₜ-relation[V] rule := by unfold rule next; definability
  let R := boundedRelationGraph (historySpace γ.val B) B rule defR
  obtain ⟨h,hf,chosen⟩ := dc B R ⟨∅,empty⟩ (fun i hi u fn => by
    have pick (g : V) (hg : g ∈ B) (ok : rule u g) :=
      (at_iff_mem_kpair R u g).mpr (boundedRelationGraph_reads.mpr ⟨mem_historySpace.mpr ⟨i,hi,fn⟩,hg,ok⟩)
    by_cases works : ∃ z ∈ B, next u z
    · obtain ⟨z,hz,advance⟩ := works
      exact ⟨z,hz,pick z hz (.inl advance)⟩
    · exact ⟨∅,empty,pick ∅ empty (.inr ⟨works,rfl⟩)⟩)
  let good (i : V) := i ∈ γ.val → value s i ∈ domain (value h i) ∧ ∀ j ∈ i, value h j ⊆ value h i
  have all : ∀ i : Ordinal V, good i.val := by
    apply transfinite_induction good (increasing_requirement γ.val s h)
    intro i earlier hi
    have sub : i.val ⊆ γ.val := γ.ordinal.toIsTransitive.transitive _ hi
    let u := h ↾ i.val
    have uf : u ∈ B ^ i.val := restriction_fn hf sub
    have dom : domain u = i.val := domain_eq_of_mem_function uf
    have inside (j : V) (hj : j ∈ i.val) : value u j = value h j := restricted_value hf sub hj
    have directs := directed_range i uf (fun j hj k hk => by
      rw [inside j hj,inside k (i.ordinal.toIsTransitive.transitive j hj k hk)]
      exact (earlier (i.ordinal.of_mem hj).toOrdinal hj (sub j hj)).2 k hk)
    have serial (j : V) (hj : j ∈ δ.val) (f : V) (fn : f ∈ Y ^ j) :
        ∃ y ∈ Y, (⟨f,y⟩ₖ : V) ∈ r := by
      obtain ⟨y,hy,hit⟩ := total j hj f fn
      exact ⟨y,hy,(at_iff_mem_kpair _ _ _).mp hit⟩
    obtain ⟨z,valid,cut,extendsAll⟩ := extend_directed_past δ pop short serial
      (fun g hg => (read g).mp (range_subset_of_mem_function uf _ hg)) directs
      (mem_of_mem_functions clock (function_value_entry clock hi)).2
    have possible : ∃ z ∈ B, next u z := ⟨z,(read z).mpr valid,dom.symm ▸ cut,extendsAll⟩
    have law := chosen i.val hi _ ((at_iff_mem_kpair _ _ _).mpr (function_value_entry hf hi))
    have result : next u (value h i.val) := ((boundedRelationGraph_reads.mp
      ((at_iff_mem_kpair _ _ _).mp law)).2.2).resolve_right (fun impossible => impossible.1 possible)
    refine ⟨by simpa only [dom] using result.1,fun k hk => ?_⟩
    exact result.2 _ (mem_range_of_kpair_mem ((inside k hk) ▸ function_value_entry uf hk))
  have each (i : V) (hi : i ∈ γ.val) := all (γ.ordinal.of_mem hi).toOrdinal hi
  have ordered := directed_range γ hf (fun i hi => (each i hi).2)
  have coverage (i : V) (hi : i ∈ δ.val) : ∃ f ∈ range h, i ∈ domain f := by
    obtain ⟨n,hn,le⟩ := cofinal i hi
    have member := mem_range_of_kpair_mem (function_value_entry hf hn)
    have ord := ((read (value h n)).mp (range_subset_of_mem_function hf _ member)).1
    have limit := (each n hn).1
    have before : (δ.ordinal.of_mem hi).toOrdinal ≤ (ord.of_mem limit).toOrdinal := le
    exact ⟨value h n,member,lt_of_le_of_lt before (show (ord.of_mem limit).toOrdinal < ord.toOrdinal from limit)⟩
  have branch := union_legal_branches δ (fun f hf' => (read f).mp (range_subset_of_mem_function hf _ hf')) ordered coverage
  exact ⟨_,branch.1,fun i hi y hit => (at_iff_mem_kpair _ _ _).mpr (branch.2 i hi y ((at_iff_mem_kpair _ _ _).mp hit))⟩

/-- DC at γ gives DC at every ordinal enumerated by γ. The order of
the enumeration may differ from the ordinal order. Earlier legal
branches are joined at limit times before the next demand is met. -/
theorem history_choice_of_length_surjection (γ δ : Ordinal V) {s : V} (clock : s ∈ δ.val ^ γ.val)
    (onto : range s = δ.val) (dc : HistoryChoice γ.val) : HistoryChoice δ.val := by
  have shorter (α : Ordinal V) (small : α ≤ δ) (nonempty : IsNonempty α.val) :
      ∃ f ∈ α.val ^ γ.val, range f = α.val := by
    obtain ⟨q,fn,cover⟩ := subset_retraction (show α.val ⊆ δ.val from small) nonempty
    exact ⟨compose s q,compose_function clock fn,compose_onto fn onto cover⟩
  let good (i : V) := i ⊆ δ.val → HistoryChoice i
  have goodDef : ℒₛₑₜ-predicate[V] good := by
    have h : ℒₛₑₜ-predicate[V] HistoryChoice via OrdinalChoice.formula := .mk fun v => by
      have same : v = ![v 0] := by
        funext i
        have eq : i = 0 := Subsingleton.elim _ _
        subst i
        rfl
      conv_lhs => rw [same]
      exact formula_eval (V := V) (v 0)
    have sub : ℒₛₑₜ-predicate[V] (fun i => i ⊆ δ.val) := by definability
    exact sub.imp h.to_definable
  have all : ∀ α : Ordinal V, good α.val := by
    apply transfinite_induction good goodDef
    intro α prior small
    rcases eq_or_lt_of_le (bot_le : (⊥ : Ordinal V) ≤ α) with zero | positive
    · exact (dc.mono (show α ≤ γ from zero ▸ bot_le))
    · obtain ⟨f,fn,cover⟩ := shorter α small (Ordinal.pos_iff_nonempty.mp positive)
      have cofinal (i : V) (hi : i ∈ α.val) : ∃ n ∈ γ.val, i ⊆ value f n := by
        obtain ⟨n,hit⟩ := mem_range_iff.mp (cover.symm ▸ hi)
        letI := IsFunction.of_mem fn
        exact ⟨n,(mem_of_mem_functions fn hit).1,(value_of_entry hit).symm ▸ subset_refl i⟩
      exact fun Y => choice_at_cofinal_height γ α fn cofinal dc
        (fun β before => prior β before (le_trans (le_of_lt before) (show α ≤ δ from small)) Y)
  exact all δ (subset_refl _)

end OpenTuring.SetTheory.OrdinalChoice
