module
public import OpenTuring.SetTheory.Graphs.BoundedRelation
public import OpenTuring.Theory.I0.Iteration.Choice.ChoiceForcingShortSequences
public import OpenTuring.Theory.I0.Iteration.Forcing.Rank.RankHull

public section


open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.Theory.I0.Iteration
open OpenTuring.SetTheory (MembershipEndEmbedding)
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.SetTheory.Graphs (pair_components_in)
open OpenTuring.SetTheory.OrdinalChoice OpenTuring.SetTheory.Graphs

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

namespace RankForcing.StageEmbedding
variable {C D : Stage V} (J : StageEmbedding C D)
variable {one : V} (topIn : one ∈ D.conditions.val) (top : ∀ p ∈ D.conditions.val, Refines D.order.val p one)

/-- A member of a lifted named set that lies in the lifted hull has
a label in the *ground domain of that very name*. Thus the entire
large name pool need not be closed under short sequences. -/
theorem label_in_domain (L : C.Value → D.Value)
    (atName : ∀ a : C.Name, L (C.eval a) = D.eval (J.mapName a))
    (elem : ∀ {n : Nat} (φ : Formula n) (v : Fin n → C.Value),
      φ.eval (domainMem C.images) v ↔ φ.eval (domainMem D.images) (L ∘ v))
    {H : D.Extension} (image : ∀ z : D.Extension, z ∈ H ↔ ∃ a, (L a).val = z)
    (a : C.Name) {z : D.Extension} (inside : z ∈ H) (member : z ∈ (D.eval (J.mapName a)).val) :
    ∃ b : C.Name, b.val ∈ domain a.val ∧ (D.eval (J.mapName b)).val = z := by
  obtain ⟨u,rfl⟩ := (image z).mp inside
  have placed : (L u).val ∈ (L (C.eval a)).val := (atName a).symm ▸ member
  let args : Fin 2 → C.Value := ![u,C.eval a]
  have equiv := elem (.mem 0 1 : Formula 2) args
  simp only [Formula.eval,domainMem,Function.comp_apply,show args 0 = u from rfl,show args 1 = C.eval a from rfl] at equiv
  have seen : u.val ∈ (C.eval a).val := equiv.mpr placed
  obtain ⟨b,p,hit,_,equal⟩ := ((genericNameModel C.trans C.generic C.refl).members u.val a.val).mp seen
  have bt := (pair_components_in C.namesTransitive (C.namesTransitive.transitive a.val a.property _ hit)).1
  let t : C.Name := ⟨b,bt⟩
  have same : C.eval t = u := Subtype.ext equal
  exact ⟨t,mem_domain_of_kpair_mem hit,congrArg Subtype.val ((atName t).symm.trans (congrArg L same))⟩

include topIn top in
/-- A short history of elements of a named state space in the lifted
hull is pointwise represented by a *ground sequence of labels*. This
uses the concrete forcing's closure, not an external choice of names. -/
theorem ground_labels_for_history (L : C.Value → D.Value)
    (atName : ∀ a : C.Name, L (C.eval a) = D.eval (J.mapName a))
    (elem : ∀ {n : Nat} (φ : Formula n) (v : Fin n → C.Value),
      φ.eval (domainMem C.images) v ↔ φ.eval (domainMem D.images) (L ∘ v))
    {H : D.Extension} (image : ∀ z : D.Extension, z ∈ H ↔ ∃ a, (L a).val = z)
    {g : V} (graph : g ∈ D.names.val ^ C.names.val) (acts : ∀ b : C.Name, value g b.val = (J.mapName b).val)
    (a : C.Name) (pop : IsNonempty (domain a.val)) (i : Ordinal V) (dc : HistoryChoice i.val)
    (closed : ClosedChoice.ClosedThrough D.conditions.val D.order.val i) (f : D.Extension)
    (fn : letI := generic_extension_zf D.trans D.generic D.refl topIn top
      f ∈ ((D.eval (J.mapName a)).val ∩ H) ^ (check D.trans D.generic D.refl one i.val)) :
    letI := generic_extension_zf D.trans D.generic D.refl topIn top
    ∃ s ∈ (domain a.val) ^ i.val, ∀ n ∈ i.val, ∃ b : C.Name, b.val = value s n ∧
      (⟨check D.trans D.generic D.refl one n,(D.eval (J.mapName b)).val⟩ₖ : D.Extension) ∈ f := by
  letI := generic_extension_zf D.trans D.generic D.refl topIn top
  let e := checkEmbedding D.trans D.generic D.refl topIn top
  let N := genericNameModel D.trans D.generic D.refl
  obtain ⟨F,filter⟩ := generic_filter_set D.trans D.generic D.refl one
  let out (label : D.Extension) := nameValue F (value (e.toEmbedding g) label)
  have dOut : ℒₛₑₜ-function₁[D.Extension] out := DefinableFunction₁.comp (F := nameValue F)
    (hF := nameValue_definable F) (DefinableFunction₂.comp (F := value) (DefinableFunction.const (e.toEmbedding g)) (DefinableFunction.projection 0))
  have read (b : C.Name) : out (e.toEmbedding b.val) = (D.eval (J.mapName b)).val := by
    letI := IsFunction.of_mem (e.map_function graph)
    have v := value_of_entry ((e.edge_iff g b.val _).mpr (function_value_entry graph b.property))
    change nameValue F (value (e.toEmbedding g) (e.toEmbedding b.val)) = _
    rw [v,acts b]
    exact nameValue_generic D.trans D.generic D.refl topIn top filter _
  let h := (e.map_ordinal i.val i.ordinal).toOrdinal
  let B := domain a.val
  let test (n label : D.Extension) := (⟨n,out label⟩ₖ : D.Extension) ∈ f
  have dTest : ℒₛₑₜ-relation[D.Extension] test := by
    let expr : (ℒₛₑₜ).DefinableFunction (fun v : Fin 2 → D.Extension => (⟨v 0,out (v 1)⟩ₖ : D.Extension)) :=
      DefinableFunction₂.comp (F := kpair) (DefinableFunction.projection 0) (DefinableFunction₁.comp (F := out) (DefinableFunction.projection 1))
    exact DefinableRel.comp (P := Membership.mem) (DefinableFunction.const f) expr
  have dc' := closed_history_choice D.trans D.generic D.refl topIn top i dc closed
  obtain ⟨seed,hs⟩ := pop.nonempty
  have pop' : IsNonempty (e.toEmbedding B) := ⟨e.toEmbedding seed,(e.mem_iff seed B).mpr hs⟩
  have total (n : D.Extension) (hn : n ∈ h.val) : ∃ label ∈ e.toEmbedding B, test n label := by
    obtain ⟨y,hy,entry⟩ := exists_of_mem_function fn n hn
    obtain ⟨inY,inH⟩ := mem_inter_iff.mp hy
    obtain ⟨b,hb,atY⟩ := J.label_in_domain L atName elem image a inH inY
    exact ⟨e.toEmbedding b.val,(e.mem_iff b.val B).mpr hb,by change (⟨n,out (e.toEmbedding b.val)⟩ₖ : D.Extension) ∈ f; rwa [read b,atY]⟩
  obtain ⟨labels,lf,law⟩ := choose_at_indices h pop' (dc' (e.toEmbedding B)) test dTest total
  obtain ⟨s,sf,eq⟩ := closed_sequence_is_ground D.trans D.generic D.refl topIn top i dc closed B labels lf
  refine ⟨s,sf,fun n hn => ?_⟩
  have atLabel := function_value_entry sf hn
  have inDom := (mem_of_mem_functions sf atLabel).2
  obtain ⟨p,entry⟩ := mem_domain_iff.mp inDom
  let b : C.Name := ⟨value s n,(pair_components_in C.namesTransitive (C.namesTransitive.transitive _ a.property _ entry)).1⟩
  letI := IsFunction.of_mem lf
  have labelled : (⟨e.toEmbedding n,e.toEmbedding (value s n)⟩ₖ : D.Extension) ∈ labels :=
    (show e.toEmbedding s = labels from eq) ▸ (e.edge_iff s n _).mpr atLabel
  have picked := law (e.toEmbedding n) ((e.mem_iff n i.val).mpr hn)
  change (⟨e.toEmbedding n,out (value labels (e.toEmbedding n))⟩ₖ : D.Extension) ∈ f at picked
  rw [value_of_entry labelled,show out (e.toEmbedding (value s n)) = _ from read b] at picked
  exact ⟨b,rfl,picked⟩

end RankForcing.StageEmbedding
end OpenTuring.SetTheory.Forcing
