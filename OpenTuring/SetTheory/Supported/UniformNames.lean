module
public import OpenTuring.SetTheory.Supported.UniformPreobjects
public import OpenTuring.SetTheory.Supported.NamedDecoder

/-! The next name set and decoder are uniformly definable functions of
an internal history. Parameters may all vary together; no choice of an
external formula for each stage is used. -/
@[expose] public section
namespace OpenTuring.SetTheory.Supported.Uniform
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.Actions

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable (S P B D H F C N : V → V)
variable [ℒₛₑₜ-function₁[V] S] [ℒₛₑₜ-function₁[V] P] [ℒₛₑₜ-function₁[V] B]
  [ℒₛₑₜ-function₁[V] D] [ℒₛₑₜ-function₁[V] H] [ℒₛₑₜ-function₁[V] F]
  [ℒₛₑₜ-function₁[V] C] [ℒₛₑₜ-function₁[V] N]

theorem pattern : ℒₛₑₜ-function₂[V]
    (fun context object => Supported.pattern (S context) (P context) (B context) (D context) object) := by
  apply Language.Definable.substitution (f := ![fun v : Fin 3 → V => v 0, fun v => S (v 1),
    fun v => P (v 1), fun v => B (v 1), fun v => D (v 1), fun v => v 2]) pattern_defines.to_definable
  simp only [Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
  exact ⟨Language.DefinableFunction.projection _, by definability, by definability,
    by definability, by definability, Language.DefinableFunction.projection _, fun i => Fin.elim0 i⟩

theorem name : ℒₛₑₜ-relation₃[V]
    (fun context object code => Name (S context) (P context) (B context) (D context)
      (H context) (F context) (C context) object code) := by
  let _ := tokenTuple_defined (V := V)
  let _ := pattern S P B D
  apply Language.Definable.and (by definability)
  apply Language.Definable.and
    (Language.DefinableRel₃.comp (hP := tokenTuple_defined (V := V))
      (by definability) (by definability) (by definability))
  apply Language.Definable.and
  · exact Language.DefinableRel₃.comp (hP := objectSupport P B H F)
      (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1) (by definability)
  · exact Language.DefinableRel.comp (P := Eq)
      (Language.DefinableFunction.projection 2)
      (Language.DefinableFunction₂.comp (F := kpair) (by definability)
        (Language.DefinableFunction₂.comp (F := fun context object => Supported.pattern (S context) (P context) (B context) (D context) object) (hF := pattern S P B D)
          (Language.DefinableFunction.projection 0) (Language.DefinableFunction.projection 1)))

theorem names : ℒₛₑₜ-function₁[V]
    (fun context => Supported.names (N context) (S context) (P context) (B context) (D context)
      (H context) (F context) (C context)) := by
  have encoded : ℒₛₑₜ-relation[V] (fun out context => ∀ code, code ∈ out ↔
      code ∈ N context ∧ ∃ object, Name (S context) (P context) (B context) (D context)
        (H context) (F context) (C context) object code) := by
    apply Language.Definable.all
    apply Language.Definable.biconditional (by definability)
    apply Language.Definable.and (by definability)
    apply Language.Definable.exs
    exact Language.DefinableRel₃.comp (hP := name S P B D H F C)
      (Language.DefinableFunction.projection 3) (Language.DefinableFunction.projection 0)
      (Language.DefinableFunction.projection 1)
  exact encoded.of_iff fun v => by
    change v 0 = Supported.names (N (v 1)) (S (v 1)) (P (v 1)) (B (v 1)) (D (v 1))
      (H (v 1)) (F (v 1)) (C (v 1)) ↔ _
    rw [mem_ext_iff]
    simp only [mem_names]

theorem namedRead : ℒₛₑₜ-relation₃[V]
    (fun context pair output => NamedRead (S context) (P context) (B context) (D context)
      (H context) (F context) (C context) pair output) := by
  let _ := automorphisms_defines (V := V) |>.to_definable
  let _ := preobjectAct_defines (V := V) |>.to_definable
  let _ := mapsTuple_defined (V := V)
  let _ := tupleOrbit_defines (V := V) |>.to_definable
  apply Language.Definable.exs
  apply Language.Definable.and
  · exact Language.DefinableRel₃.comp (hP := name S P B D H F C)
      (Language.DefinableFunction.projection 1) (Language.DefinableFunction.projection 0) (by definability)
  · unfold OrbitValue
    definability

theorem namedDecoder : ℒₛₑₜ-function₁[V]
    (fun context => Supported.namedDecoder (N context) (S context) (P context) (B context) (D context)
      (H context) (F context) (C context)) := by
  let _ := names S P B D H F C N
  let _ := nameDomain_defines (V := V) |>.to_definable
  have encoded : ℒₛₑₜ-relation[V] (fun out context => ∀ point, point ∈ out ↔
      point ∈ nameDomain (P context) (H context)
        (Supported.names (N context) (S context) (P context) (B context) (D context)
          (H context) (F context) (C context)) ×ˢ C context ∧
      ∃ pair output, point = (⟨pair, output⟩ₖ : V) ∧
        NamedRead (S context) (P context) (B context) (D context) (H context) (F context) (C context) pair output) := by
    apply Language.Definable.all
    apply Language.Definable.biconditional (by definability)
    apply Language.Definable.and
    · exact Language.DefinableRel.comp (P := Membership.mem)
        (Language.DefinableFunction₂.comp (F := prod)
          (Language.DefinableFunction₃.comp (F := nameDomain) (hF := nameDomain_defines.to_definable)
            (by definability) (by definability)
            (Language.DefinableFunction₁.comp (hF := names S P B D H F C N)
              (Language.DefinableFunction.projection 2))) (by definability))
        (Language.DefinableFunction.projection 0)
    apply Language.Definable.exs
    apply Language.Definable.exs
    apply Language.Definable.and (by definability)
    exact Language.DefinableRel₃.comp (hP := namedRead S P B D H F C)
      (Language.DefinableFunction.projection 4) (Language.DefinableFunction.projection 1)
      (Language.DefinableFunction.projection 0)
  exact encoded.of_iff fun v => by
    change v 0 = Supported.namedDecoder (N (v 1)) (S (v 1)) (P (v 1)) (B (v 1)) (D (v 1))
      (H (v 1)) (F (v 1)) (C (v 1)) ↔ _
    rw [mem_ext_iff]
    simp only [Supported.namedDecoder, mem_boundedRelationGraph]

end OpenTuring.SetTheory.Supported.Uniform
