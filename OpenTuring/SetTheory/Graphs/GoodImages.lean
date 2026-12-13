module
public import OpenTuring.SetTheory.Graphs.SelfCodeSyntax
public import OpenTuring.SetTheory.Graphs.Multimap

open OpenTuring.Graph (TotalStrongMultimap)

/-!
# Choice-free elementary reductions for the graph sentence

Each vertex keeps every output satisfying the graph relation, so the
construction works in ZF without a choice function.
-/

@[expose] public section
namespace OpenTuring.SetTheory.Graph

universe u v w
variable {α : Type u}

/-- The local existential clause of the selected sentence. -/
def GoodImage (carrier : α → Prop) (edge candidate : α → α → Prop)
    (x u : α) : Prop :=
  carrier u ∧ candidate x u ∧
    ∀ v, carrier v → ∀ y, candidate y v → edge x y → edge u v

/-- The specified relation of *all* good choices.  This is a predicate
definition; constructing it as a set in a ZF model additionally uses Separation. -/
def GoodRelation (carrier : α → Prop) (edge candidate : α → α → Prop)
    (x u : α) : Prop :=
  carrier x ∧ GoodImage carrier edge candidate x u

theorem goodRelation_subrelation (carrier : α → Prop)
    (edge candidate : α → α → Prop) {x u : α} :
    GoodRelation carrier edge candidate x u → candidate x u := by
  intro h
  exact h.2.2.1

theorem goodRelation_totalStrongMultimap (carrier : α → Prop)
    (edge candidate : α → α → Prop)
    (h : ∀ x, carrier x → ∃ u, GoodImage carrier edge candidate x u) :
    TotalStrongMultimap carrier edge (GoodRelation carrier edge candidate) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x u hxu
    exact ⟨hxu.1, hxu.2.1⟩
  · intro x hx
    rcases h x hx with ⟨u, hu⟩
    exact ⟨u, hx, hu⟩
  · intro x y u v hxy hxu hyv
    exact hxu.2.2.2 v hyv.2.1 y hyv.2.2.1 hxy

theorem goodRelation_missingDiagonal (carrier : α → Prop)
    (edge candidate : α → α → Prop) (z : α) (hz : ¬candidate z z) :
    ¬GoodRelation carrier edge candidate z z := by
  intro h
  exact hz (goodRelation_subrelation carrier edge candidate h)

/-- Every satisfying instance yields a total strong multivalued graph map,
with the same excluded diagonal.  The quantifiers are over arbitrary predicates,
so this theorem alone is not a set-existence theorem in ZF. -/
theorem graphSentenceMeaning_has_multimap (mem : α → α → Prop)
    (h : GraphSentenceMeaning mem) :
    ∃ a, ∀ G, ∃ R : α → α → Prop,
      TotalStrongMultimap (fun x => mem x G) (Decoded mem G G) R ∧
        ∃ z, mem z a ∧ ¬R z z := by
  rcases h with ⟨a, ha⟩
  refine ⟨a, ?_⟩
  intro G
  rcases ha G with ⟨H, hg, z, hza, hz⟩
  exact ⟨GoodRelation (fun x => mem x G) (Decoded mem G G) (Decoded mem G H),
    goodRelation_totalStrongMultimap _ _ _ hg,
    z, hza, goodRelation_missingDiagonal _ _ _ z hz⟩

/-- Edges confined to a nonisolated part force every good output of an original
vertex back into that part.  Only one outgoing edge is used at a time. -/
theorem nonisolated_closed {carrier part : α → Prop}
    {edge relation : α → α → Prop}
    (hmap : TotalStrongMultimap carrier edge relation)
    (hsub : ∀ x, part x → carrier x)
    (hout : ∀ x, part x → ∃ y, part y ∧ edge x y)
    (hedge : ∀ x y, carrier x → carrier y → edge x y → part x ∧ part y)
    {x u : α} (hx : part x) (hxu : relation x u) : part u := by
  rcases hout x hx with ⟨y, hy, hxy⟩
  rcases hmap.total y (hsub y hy) with ⟨v, hyv⟩
  exact (hedge u v (hmap.supported hxu).2 (hmap.supported hyv).2
    (hmap.preserves hxy hxu hyv)).1

/-- Restriction to the original nonisolated graph remains total and strongly
edge preserving.  This is the local restriction step used by the self-code. -/
theorem restrict_nonisolated {carrier part : α → Prop}
    {edge relation : α → α → Prop}
    (hmap : TotalStrongMultimap carrier edge relation)
    (hsub : ∀ x, part x → carrier x)
    (hout : ∀ x, part x → ∃ y, part y ∧ edge x y)
    (hedge : ∀ x y, carrier x → carrier y → edge x y → part x ∧ part y) :
    TotalStrongMultimap part edge
      (fun x u => part x ∧ part u ∧ relation x u) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x u h
    exact ⟨h.1, h.2.1⟩
  · intro x hx
    rcases hmap.total x (hsub x hx) with ⟨u, hu⟩
    exact ⟨u, hx, nonisolated_closed hmap hsub hout hedge hx hu, hu⟩
  · intro x y u v hxy hxu hyv
    exact hmap.preserves hxy hxu.2.2 hyv.2.2

/-- Two nonempty fibers whose every cross-pair is a matching edge are both
singletons.  The witnesses are eliminated locally; no choice function is used. -/
theorem matching_fibers_unique {β : Type v} {γ : Type w}
    (left : β → Prop) (right : γ → Prop) (copy : β → γ)
    (hinj : ∀ {x y}, copy x = copy y → x = y)
    (hl : ∃ x, left x) (hr : ∃ y, right y)
    (hmatch : ∀ x y, left x → right y → y = copy x) :
    (∃ x, left x ∧ ∀ x', left x' → x' = x) ∧
      (∃ y, right y ∧ ∀ y', right y' → y' = y) := by
  rcases hl with ⟨x, hx⟩
  rcases hr with ⟨y, hy⟩
  constructor
  · refine ⟨x, hx, ?_⟩
    intro x' hx'
    exact hinj ((hmatch x' y hx' hy).symm.trans (hmatch x y hx hy))
  · refine ⟨y, hy, ?_⟩
    intro y' hy'
    exact (hmatch x y' hx hy').trans (hmatch x y hx hy).symm

end OpenTuring.SetTheory.Graph
