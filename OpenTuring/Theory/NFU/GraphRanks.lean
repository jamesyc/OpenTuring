module
public import OpenTuring.Theory.NFU.GraphRaising
public import OpenTuring.Theory.NFU.RankComparison

/-! Represented ranks of graph types and their six-level covariance.
The weak and strict comparisons are represented relations. Preservation and
reflection use separate low and high variables, so their proofs never assume
that graph raising is homogeneous. -/
@[expose] public section
namespace OpenTuring.Theory.NFU.SetModel
open OpenTuring.SetTheory.Arithmetic
open OpenTuring.SetTheory.Membership
open NF (Definable)
variable {V : Type u} {S : V → Prop} {E : V → V → Prop} [Nonempty V]
variable (model : SetModel S E)

def GraphRankLe (x y : V) : Prop := RankLe E model.GraphMembership x y

def GraphRankLt (x y : V) : Prop := RankLt E model.GraphMembership x y

theorem graphRankLe_defined {n : Nat} {types : Fin n → Int} (x y : Fin n)
    (same : types x = types y) :
    Definable E types (fun args => model.GraphRankLe (args x) (args y)) :=
  (Definable.rankLe (model.graphMembership_defined 0 1 rfl)).binaryRelation x y same

theorem graphRankLt_defined {n : Nat} {types : Fin n → Int} (x y : Fin n)
    (same : types x = types y) :
    Definable E types (fun args => model.GraphRankLt (args x) (args y)) :=
  (Definable.rankLt (model.graphMembership_defined 0 1 rfl)).binaryRelation x y same

theorem graphRank_iff {x y : V} : model.GraphRankLe x y ↔
    ∀a, model.GraphMembership a x → ∃b, model.GraphMembership b y ∧ model.GraphRankLe a b :=
  model.rank_iff (model.graphMembership_defined 0 1 rfl)

theorem graphRank_refl (x : V) : model.GraphRankLe x x :=
  model.rank_refl (model.graphMembership_defined 0 1 rfl) model.graphMembership_wellFounded x

theorem graphRank_trans {x y z : V} (first : model.GraphRankLe x y) (second : model.GraphRankLe y z) :
    model.GraphRankLe x z :=
  model.rank_trans (model.graphMembership_defined 0 1 rfl) model.graphMembership_wellFounded first second

theorem graphRank_le_of_member {x y : V} (member : model.GraphMembership x y) : model.GraphRankLe x y :=
  model.rank_le_of_edge (model.graphMembership_defined 0 1 rfl) model.graphMembership_wellFounded member

theorem graphRank_lt_of_member {x y : V} (member : model.GraphMembership x y) : model.GraphRankLt x y :=
  model.rank_lt_of_edge (model.graphMembership_defined 0 1 rfl) model.graphMembership_wellFounded member

theorem graphRank_le_of_lt {x y : V} (rank : model.GraphRankLt x y) : model.GraphRankLe x y :=
  model.rank_le_of_lt (model.graphMembership_defined 0 1 rfl) model.graphMembership_wellFounded rank

theorem graphRank_lt_of_le_of_lt {x y z : V} (first : model.GraphRankLe x y)
    (second : model.GraphRankLt y z) : model.GraphRankLt x z :=
  model.rank_lt_of_le_of_lt (model.graphMembership_defined 0 1 rfl) model.graphMembership_wellFounded first second

theorem graphRank_lt_of_lt_of_le {x y z : V} (first : model.GraphRankLt x y)
    (second : model.GraphRankLe y z) : model.GraphRankLt x z :=
  model.rank_lt_of_lt_of_le (model.graphMembership_defined 0 1 rfl) model.graphMembership_wellFounded first second

theorem graphRank_lt_irrefl (x : V) : ¬model.GraphRankLt x x :=
  model.rank_lt_irrefl (model.graphMembership_defined 0 1 rfl) model.graphMembership_wellFounded x

theorem graphRank_dichotomy (x y : V) : model.GraphRankLe x y ∨ model.GraphRankLt y x :=
  model.rank_dichotomy (model.graphMembership_defined 0 1 rfl) model.graphMembership_wellFounded x y

theorem graphRank_total (x y : V) : model.GraphRankLe x y ∨ model.GraphRankLe y x :=
  model.rank_total (model.graphMembership_defined 0 1 rfl) model.graphMembership_wellFounded x y

/-- The raised comparison has a genuine stratified definition with the two
outputs six types above the two inputs. -/
theorem graphRank_raised_defined : Definable E (fun _ : Fin 2 => 0)
    (fun args => model.GraphRankLe (model.graphRaise (args 0)) (model.graphRaise (args 1))) := by
  let types : Fin 4 → Int := Fin.cases 6 (Fin.cases 6 (fun _ => 0))
  have first : Definable E types (fun args => model.graphRaise (args 2) = args 0) :=
    model.graphRaise_defined 2 0 rfl
  have second : Definable E types (fun args => model.graphRaise (args 3) = args 1) :=
    model.graphRaise_defined 3 1 rfl
  have rank : Definable E types (fun args => model.GraphRankLe (args 0) (args 1)) :=
    model.graphRankLe_defined 0 1 rfl
  apply (first.and (second.and rank)).ex_first.ex_first.congr
  intro args
  change (∃v u, model.graphRaise (args 0) = u ∧ model.graphRaise (args 1) = v ∧
    model.GraphRankLe u v) ↔ _
  constructor
  · rintro ⟨v,u,rfl,rfl,rank⟩
    exact rank
  · intro rank
    exact ⟨model.graphRaise (args 1),model.graphRaise (args 0),rfl,rfl,rank⟩

theorem graphRank_raise {x y : V} (rank : model.GraphRankLe x y) :
    model.GraphRankLe (model.graphRaise x) (model.graphRaise y) := by
  apply model.rank_least (Q := fun a b => model.GraphRankLe (model.graphRaise a) (model.graphRaise b))
    model.graphRank_raised_defined ?_ rank
  intro a b matching
  apply RankLe.grow
  intro raised before
  obtain ⟨lower,edge,rfl⟩ := (model.graphRaise_members a raised).mp before
  obtain ⟨upper,target,comparison⟩ := matching lower edge
  exact ⟨model.graphRaise upper,(model.graphRaise_members b _).mpr ⟨upper,target,rfl⟩,comparison⟩

/-- The reflection predicate quantifies low-level preimages of two high-level
objects. Shifting the whole formula makes it an admitted least-relation test. -/
theorem graphRank_preimages_defined : Definable E (fun _ : Fin 2 => 0)
    (fun args => ∀x y, model.graphRaise x = args 0 → model.graphRaise y = args 1 →
      model.GraphRankLe x y) := by
  let types : Fin 4 → Int := Fin.cases 0 (Fin.cases 0 (fun _ => 6))
  have first : Definable E types (fun args => model.graphRaise (args 1) = args 2) :=
    model.graphRaise_defined 1 2 rfl
  have second : Definable E types (fun args => model.graphRaise (args 0) = args 3) :=
    model.graphRaise_defined 0 3 rfl
  have rank : Definable E types (fun args => model.GraphRankLe (args 1) (args 0)) :=
    model.graphRankLe_defined 1 0 rfl
  exact ((first.imp (second.imp rank)).all_first.all_first).translate (-6)

theorem graphRank_reflect {x y : V}
    (rank : model.GraphRankLe (model.graphRaise x) (model.graphRaise y)) : model.GraphRankLe x y := by
  have all : ∀a b, model.graphRaise a = model.graphRaise x →
      model.graphRaise b = model.graphRaise y → model.GraphRankLe a b := by
    apply model.rank_least (Q := fun u v => ∀a b, model.graphRaise a = u →
      model.graphRaise b = v → model.GraphRankLe a b) model.graphRank_preimages_defined ?_ rank
    intro u v matching a b raisedA raisedB
    apply RankLe.grow
    intro lower edge
    have raisedEdge : model.GraphMembership (model.graphRaise lower) u :=
      raisedA ▸ (model.graphRaise_members a _).mpr ⟨lower,edge,rfl⟩
    obtain ⟨upper,target,comparison⟩ := matching (model.graphRaise lower) raisedEdge
    have target' : model.GraphMembership upper (model.graphRaise b) := raisedB.symm ▸ target
    obtain ⟨original,originalEdge,raisedOriginal⟩ := (model.graphRaise_members b upper).mp target'
    exact ⟨original,originalEdge,comparison lower original rfl raisedOriginal⟩
  exact all x y rfl rfl

theorem graphRank_raise_iff (x y : V) :
    model.GraphRankLe (model.graphRaise x) (model.graphRaise y) ↔ model.GraphRankLe x y :=
  ⟨model.graphRank_reflect,model.graphRank_raise⟩

theorem graphRankLt_raise_iff (x y : V) :
    model.GraphRankLt (model.graphRaise x) (model.graphRaise y) ↔ model.GraphRankLt x y := by
  constructor
  · rintro ⟨upper,target,rank⟩
    obtain ⟨original,edge,rfl⟩ := (model.graphRaise_members y upper).mp target
    exact ⟨original,edge,model.graphRank_reflect rank⟩
  · rintro ⟨upper,target,rank⟩
    exact ⟨model.graphRaise upper,(model.graphRaise_members y _).mpr ⟨upper,target,rfl⟩,
      model.graphRank_raise rank⟩

end OpenTuring.Theory.NFU.SetModel
