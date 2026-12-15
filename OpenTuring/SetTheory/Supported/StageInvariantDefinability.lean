module
public import OpenTuring.SetTheory.Supported.StageInvariant

/-! The invariant is one first-order definable predicate on the model's
ordinal indices. This permits internal ordinal induction without external
well-foundedness of a model or an external induction on its ordinals. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem stageActionLaws_iff {pool books height objects actions : V} :
    StageActionLaws pool books height objects actions ↔
      (∀ graph ∈ automorphisms pool books height, Permutation objects (value actions graph)) ∧
      value actions (SetTheory.identity (tokens pool height)) = SetTheory.identity objects ∧
      ∀ first ∈ automorphisms pool books height, ∀ second ∈ automorphisms pool books height,
        value actions (SetTheory.compose first second) = SetTheory.compose (value actions first) (value actions second) :=
  ⟨fun h => ⟨h.permutations, h.identity, h.compose⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

theorem ordinaryStage_iff {pool types books decoders actions height : V} :
    OrdinaryStage pool types books decoders actions height ↔
      Decoding pool books height (value types height) (value decoders height) ∧
      StageActionLaws pool books height (value types height) (value actions height) ∧
      (∀ graph ∈ automorphisms pool books height,
        DecodingMaps pool books height (value decoders height) graph (value (value actions height) graph)) ∧
      (∀ graph ∈ automorphisms pool books height, ∀ object ∈ value types height,
        (⟨object, preobjectAct (lowerFamilies pool books actions height) graph object⟩ₖ : V) ∈ value (value actions height) graph) ∧
      (∀ label ∈ Pool.labels pool, literal pool label ∈ value types height) ∧
      (∀ object ∈ value types height, SupportedObject pool types books decoders height (lowerFamilies pool books actions height) object) ∧
      ∀ code tuple object, (⟨(⟨code, tuple⟩ₖ : V), object⟩ₖ : V) ∈ value decoders height →
        ObjectSupport pool books height (lowerFamilies pool books actions height) object (range tuple) :=
  ⟨fun h => ⟨h.decoding, h.action, h.decoder_maps, h.action_entries, h.literals, h.supported, h.decoder_support⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

theorem lowerFamilies_at_defined (pool books actions : V) :
    ℒₛₑₜ-function₁[V] (fun height => lowerFamilies pool books actions height) :=
  Language.DefinableFunction₄.comp (F := lowerFamilies) (hF := lowerFamilies_defines.to_definable)
    (Language.DefinableFunction.const pool) (Language.DefinableFunction.const books)
    (Language.DefinableFunction.const actions) (Language.DefinableFunction.projection 0)

theorem stageActionLaws_at_defined (pool types books actions : V) :
    ℒₛₑₜ-predicate[V] (fun height => StageActionLaws pool books height (value types height) (value actions height)) := by
  let _ := permutation_defined (V := V)
  let _ := automorphisms_defines (V := V) |>.to_definable
  let _ := tokens_defined (V := V)
  let _ := compose_defines (V := V) |>.to_definable
  have encoded : ℒₛₑₜ-predicate[V] (fun height =>
      (∀ graph ∈ automorphisms pool books height, Permutation (value types height) (value (value actions height) graph)) ∧
      value (value actions height) (SetTheory.identity (tokens pool height)) = SetTheory.identity (value types height) ∧
      ∀ first ∈ automorphisms pool books height, ∀ second ∈ automorphisms pool books height,
        value (value actions height) (SetTheory.compose first second) =
          SetTheory.compose (value (value actions height) first) (value (value actions height) second)) := by
    apply Language.Definable.and
    · apply Language.Definable.all
      apply Language.Definable.imp (by definability)
      exact Language.DefinableRel.comp (hP := permutation_defined (V := V)) (by definability) (by definability)
    apply Language.Definable.and
    · definability
    · apply Language.Definable.all
      apply Language.Definable.imp (by definability)
      apply Language.Definable.all
      apply Language.Definable.imp (by definability)
      exact Language.DefinableRel.comp (P := Eq) (by definability) (by definability)
  exact encoded.of_iff fun _ => stageActionLaws_iff

theorem decodingMaps_at_defined (pool books decoders actions : V) :
    ℒₛₑₜ-relation[V] (fun height graph =>
      DecodingMaps pool books height (value decoders height) graph (value (value actions height) graph)) := by
  apply Language.Definable.substitution (f := ![fun _ : Fin 2 → V => pool, fun _ => books,
    fun v => v 0, fun v => value decoders (v 0), fun v => v 1, fun v => value (value actions (v 0)) (v 1)])
    decodingMaps_defines.to_definable
  simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  exact ⟨Language.DefinableFunction.const _, Language.DefinableFunction.const _,
    Language.DefinableFunction.projection _, by definability, Language.DefinableFunction.projection _,
    by definability, fun i => Fin.elim0 i⟩

theorem ordinaryStage_defined (pool types books decoders actions : V) :
    ℒₛₑₜ-predicate[V] (OrdinaryStage pool types books decoders actions) := by
  let _ := descriptorDomain_defines (V := V) |>.to_definable
  let _ := automorphisms_defines (V := V) |>.to_definable
  let _ := preobjectAct_defines (V := V) |>.to_definable
  let _ := literal_defines (V := V) |>.to_definable
  let _ := lowerFamilies_at_defined pool books actions
  let _ : ℒₛₑₜ-function₁[V] (id : V → V) := Language.DefinableFunction.projection 0
  have decoder : ℒₛₑₜ-predicate[V] (fun height => Decoding pool books height (value types height) (value decoders height)) := by
    unfold Decoding
    definability
  have commutes : ℒₛₑₜ-predicate[V] (fun height => ∀ graph ∈ automorphisms pool books height,
      DecodingMaps pool books height (value decoders height) graph (value (value actions height) graph)) := by
    apply Language.Definable.all
    apply Language.Definable.imp (by definability)
    exact Language.DefinableRel.comp (hP := decodingMaps_at_defined pool books decoders actions)
      (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 0)
  have entries : ℒₛₑₜ-predicate[V] (fun height => ∀ graph ∈ automorphisms pool books height,
      ∀ object ∈ value types height, (⟨object, preobjectAct (lowerFamilies pool books actions height) graph object⟩ₖ : V) ∈
        value (value actions height) graph) := by
    apply Language.Definable.all
    apply Language.Definable.imp (by definability)
    apply Language.Definable.all
    apply Language.Definable.imp (by definability)
    exact Language.DefinableRel.comp (P := Membership.mem) (by definability)
      (Language.DefinableFunction₂.comp (F := kpair) (Language.DefinableFunction.projection 0)
        (Language.DefinableFunction₃.comp (F := preobjectAct) (hF := preobjectAct_defines.to_definable)
          (Language.DefinableFunction₁.comp (F := fun height => lowerFamilies pool books actions height)
            (hF := lowerFamilies_at_defined pool books actions) (Language.DefinableFunction.projection 2))
          (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 0)))
  have literals : ℒₛₑₜ-predicate[V] (fun height => ∀ label ∈ Pool.labels pool, literal pool label ∈ value types height) := by
    definability
  have supported : ℒₛₑₜ-predicate[V] (fun height => ∀ object ∈ value types height,
      SupportedObject pool types books decoders height (lowerFamilies pool books actions height) object) := by
    apply Language.Definable.all
    apply Language.Definable.imp (by definability)
    exact Language.DefinableRel.comp (hP := Uniform.supported (fun _ => pool) (fun _ => types)
      (fun _ => books) (fun _ => decoders) id (fun height => lowerFamilies pool books actions height))
      (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 0)
  have supports : ℒₛₑₜ-predicate[V] (fun height => ∀ code tuple object,
      (⟨(⟨code, tuple⟩ₖ : V), object⟩ₖ : V) ∈ value decoders height →
        ObjectSupport pool books height (lowerFamilies pool books actions height) object (range tuple)) := by
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.all
    apply Language.Definable.imp (by definability)
    exact Language.DefinableRel₃.comp (hP := Uniform.objectSupport (fun _ => pool) (fun _ => books) id
      (fun height => lowerFamilies pool books actions height))
      (Language.DefinableFunction.projection 3) (Language.DefinableFunction.projection 0) (by definability)
  exact (decoder.and ((stageActionLaws_at_defined pool types books actions).and
    (commutes.and (entries.and (literals.and (supported.and supports)))))).of_iff fun _ => ordinaryStage_iff

end OpenTuring.SetTheory.Supported
