module
public import OpenTuring.SetTheory.Classes.TransitiveClassStages
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Compact

public section

open OpenTuring.SetTheory.Classes (relativeConstructibleStage relativeConstructibleStage_defines)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Classes (TransitiveClass)
namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment OpenTuring.SetTheory.RelativeHierarchy OpenTuring.Theory.I0.Iteration
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)

open OpenTuring.SetTheory.Classes (relativeConstructibleStageDef)
variable {V : Type} [SetStructure V] [Nonempty V]

/-- Truth of an ambient sentence in the set whose name occupies the head
slot. Other named parameters remain available to the finite hull type. -/
private def setAxiom (n : Nat) (σ : SetTheorySentence) : Formula (n+1) :=
  rename (lower σ id Empty.elim).restrictTo (fun _ => 0)

attribute [local instance] stageSetStructure

omit [Nonempty V] in
private theorem setAxiom_iff {n : Nat} (σ : SetTheorySentence) (t : V) (v : Fin n → V)
    [Nonempty (Domain (fun a b : V => a ∈ b) t)] :
    (setAxiom n σ).eval (· ∈ ·) (Fin.cases t v) ↔ (Domain (fun a b : V => a ∈ b) t)↓[ℒₛₑₜ] ⊧ σ := by
  let f := lower σ id Empty.elim
  let vals : Fin 0 → Domain (fun a b : V => a ∈ b) t := ![]
  have only : (Fin.cases (motive := fun _ => V) t v) ∘ (fun _ : Fin 1 => (0 : Fin (n+1))) =
      Fin.snoc (fun i => (vals i).val) t := by
    funext i
    exact Fin.lastCases rfl (fun i => i.elim0) i
  rw [setAxiom,rename_eval,only]
  exact (f.eval_restrictTo (· ∈ ·) t vals).trans (closed_eval (V := Domain (fun a b : V => a ∈ b) t) σ)

/-- Realize all standard ZF axioms in a single named hull of an elementary
extension. No set in the original model must itself satisfy full ZF. -/
theorem extend_with_zf_hull {n : Nat} (v : Fin n → V) (law : Formula (n+1))
    (finite : ∀ F : Finset {σ : SetTheorySentence // σ ∈ (𝗭𝗙 : SetTheory)}, ∃ t : V,
      ∃ live : IsNonempty t,
        letI : Nonempty (Domain (fun a b : V => a ∈ b) t) := ⟨⟨live.nonempty.choose,live.nonempty.choose_spec⟩⟩
        law.eval (· ∈ ·) (Fin.cases t v) ∧ ∀ i ∈ F, (Domain (fun a b : V => a ∈ b) t)↓[ℒₛₑₜ] ⊧ i.val) :
    ∃ (M : Type) (s : SetStructure M) (_ : Nonempty M) (e : V → M) (t : M),
      (∀ {k : Nat} (φ : Formula k) (a : Fin k → V), φ.eval (· ∈ ·) a ↔ φ.eval (· ∈ ·) (e ∘ a)) ∧
      ∃ live : IsNonempty t,
        letI : Nonempty (Domain (fun a b : M => a ∈ b) t) := ⟨⟨live.nonempty.choose,live.nonempty.choose_spec⟩⟩
        law.eval (· ∈ ·) (Fin.cases t (e ∘ v)) ∧ (Domain (fun a b : M => a ∈ b) t)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  classical
  let Ax := {σ : SetTheorySentence // σ ∈ (𝗭𝗙 : SetTheory)}
  let nonempty : Formula (n+1) := .ex (.mem 0 1)
  have testNonempty {M : Type} [SetStructure M] (t : M) (args : Fin n → M) :
      nonempty.eval (· ∈ ·) (Fin.cases t args) ↔ IsNonempty t := by
    change (∃ x : M, x ∈ t) ↔ IsNonempty t
    exact isNonempty_def.symm
  let tests : Option Ax → Formula (n+1) := fun i => match i with
    | none => nonempty.conjunction law
    | some σ => setAxiom n σ.val
  have localTest (F : Finset (Option Ax)) : ∃ t : V, ∀ i ∈ F, (tests i).eval (· ∈ ·) (Fin.cases t v) := by
    obtain ⟨t,live,holds,fs⟩ := finite (Finset.eraseNone F)
    refine ⟨t,fun i hi => ?_⟩
    cases i with
    | none => exact (Formula.eval_conjunction _ _ _ _).mpr ⟨(testNonempty t v).mpr live,holds⟩
    | some σ =>
      let _ : Nonempty (Domain (fun a b : V => a ∈ b) t) := ⟨⟨live.nonempty.choose,live.nonempty.choose_spec⟩⟩
      exact (setAxiom_iff σ.val t v).mpr (fs σ (Finset.mem_eraseNone.mpr hi))
  obtain ⟨M,structureM,inh,e,t,elem,many⟩ := elementary_extension_realizing v tests localTest
  have both := (Formula.eval_conjunction _ _ _ _).mp (many none)
  have live := (testNonempty t (e ∘ v)).mp both.1
  let _ : Nonempty (Domain (fun a b : M => a ∈ b) t) := ⟨⟨live.nonempty.choose,live.nonempty.choose_spec⟩⟩
  exact ⟨M,structureM,inh,e,t,elem,live,both.2,⟨fun σ hσ => (setAxiom_iff σ t (e ∘ v)).mp (many (some ⟨σ,hσ⟩))⟩⟩

/-- Construction of a bad rule inside a named stage. The length is
named separately from the existential ordinal indexing that stage. -/
def locatedBadDef : SetTheorySemisentence 2 :=
  “C γ. ∃ W α S r, !sUnion.dfn W C ∧ !IsOrdinal.dfn α ∧ !relativeConstructibleStageDef S C α ∧
    W ∈ S ∧ C ∈ S ∧ γ ∈ S ∧ r ∈ S ∧ ¬!solvesTableDef W C γ r”

variable [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem located_bad_eval (C γ : V) :
    locatedBadDef.Evalb ![C,γ] ↔ ∃ α : Ordinal V,
      let S := relativeConstructibleStage C α.val
      ⋃ˢ C ∈ S ∧ C ∈ S ∧ γ ∈ S ∧ ∃ r ∈ S, ¬SolvesTable (⋃ˢ C) C γ r := by
  simp [locatedBadDef,sUnion.defined.iff,IsOrdinal.defined.iff,relativeConstructibleStage_defines.iff,
    solvesTable_defines.iff,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const,-Subtype.exists]
  exact ⟨fun ⟨a,ord,w,c,g,r,hr,bad⟩ => ⟨ord.toOrdinal,w,c,g,r,hr,bad⟩,
    fun ⟨a,w,c,g,r,hr,bad⟩ => ⟨a.val,a.ordinal,w,c,g,r,hr,bad⟩⟩

/-- An internal ordinal of the collapsed model indexes the same level
externally. Hence a transitive ZF hull with its ordinals below Θ yields
an ambient offending rule in a stage below Θ. -/
theorem locate_from_zf_hull {T : V} (tr : IsTransitive T) [Nonempty (Domain (fun a b : V => a ∈ b) T)]
    [full : (Domain (fun a b : V => a ∈ b) T)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (omega : (ω : V) ∈ T)
    (C γ : Domain (fun a b : V => a ∈ b) T) (transitive : IsTransitive C.val) (θ : V)
    (bound : ∀ a ∈ T, IsOrdinal a → a ∈ θ) (bad : locatedBadDef.Evalb ![C,γ]) :
    ∃ α : Ordinal V, α.val ∈ θ ∧
      let S := relativeConstructibleStage C.val α.val
      ⋃ˢ C.val ∈ S ∧ C.val ∈ S ∧ γ.val ∈ S ∧ ∃ r ∈ S, ¬SolvesTable (⋃ˢ C.val) C.val γ.val r := by
  let P (x : V) := x ∈ T
  letI : TransitiveClass P := ⟨fun h mem => tr.transitive _ h _ mem,by unfold P; definability⟩
  letI : Nonempty (Subtype P) := ⟨C⟩
  letI : (Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := full
  letI : TransitiveClass.ContainsOmega P := ⟨omega⟩
  obtain ⟨β,hw,hc,hg,r,hr,fails⟩ := (located_bad_eval C γ).mp bad
  let α := ((TransitiveClass.ordinal_iff (P := P) β.val).mp β.ordinal).toOrdinal
  have stage := TransitiveClass.stage_val (P := P) C transitive β.val β.ordinal
  have law := (solvesTable_defines.iff ![⋃ˢ C,C,γ,r]).not.mpr fails
  have abs := bounded_set_absolute tr solvesTable_bounded ![⋃ˢ C,C,γ,r]
  have env : Subtype.val ∘ ![⋃ˢ C,C,γ,r] = ![⋃ˢ C.val,C.val,γ.val,r.val] := by
    funext i; fin_cases i
    · exact TransitiveClass.sUnion_val (P := P) C
    all_goals rfl
  rw [env] at abs
  refine ⟨α,bound _ β.val.property α.ordinal,?_,stage ▸ hc,stage ▸ hg,r.val,stage ▸ hr,?_⟩
  · have w := (TransitiveClass.sUnion_val (P := P) C) ▸ (show (⋃ˢ C).val ∈ (relativeConstructibleStage C β.val).val from hw)
    exact stage ▸ w
  · exact fun holds => law (abs.mpr ((solvesTable_defines.iff _).mpr holds))

/-- An offending rule in a named earlier stage is visible in a full
reserve that contains the stage and its index. -/
theorem located_bad_in_reserve {T : V} (tr : IsTransitive T) [Nonempty (Domain (fun a b : V => a ∈ b) T)]
    [full : (Domain (fun a b : V => a ∈ b) T)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (omega : (ω : V) ∈ T)
    (C γ : Domain (fun a b : V => a ∈ b) T) (transitive : IsTransitive C.val)
    (a : Ordinal V) (ha : a.val ∈ T) (previous : relativeConstructibleStage C.val a.val ∈ T)
    (wIn : ⋃ˢ C.val ∈ relativeConstructibleStage C.val a.val)
    (cIn : C.val ∈ relativeConstructibleStage C.val a.val)
    (gIn : γ.val ∈ relativeConstructibleStage C.val a.val)
    (bad : ∃ r ∈ relativeConstructibleStage C.val a.val, ¬SolvesTable (⋃ˢ C.val) C.val γ.val r) :
    locatedBadDef.Evalb ![C,γ] := by
  let P (x : V) := x ∈ T
  letI : TransitiveClass P := ⟨fun h mem => tr.transitive _ h _ mem,by unfold P; definability⟩
  letI : Nonempty (Subtype P) := ⟨C⟩
  letI : (Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := full
  letI : TransitiveClass.ContainsOmega P := ⟨omega⟩
  let A : Subtype P := ⟨a.val,ha⟩
  let α := ((TransitiveClass.ordinal_iff (P := P) A).mpr a.ordinal).toOrdinal
  let S := relativeConstructibleStage C α.val
  have stage : S.val = relativeConstructibleStage C.val a.val :=
    TransitiveClass.stage_val (P := P) C transitive α.val α.ordinal
  obtain ⟨r,hr,failure⟩ := bad
  let z : Subtype P := ⟨r,tr.transitive _ previous _ hr⟩
  let u : Subtype P := ⋃ˢ (show Subtype P from C)
  have w : u.val = ⋃ˢ C.val := TransitiveClass.sUnion_val (P := P) C
  have wS : u ∈ S := (congrArg (fun x : V => u.val ∈ x) stage).mpr
    ((congrArg (fun x : V => x ∈ relativeConstructibleStage C.val a.val) w).mpr wIn)
  have cS : C.val ∈ S.val := stage.symm ▸ cIn
  have gS : γ.val ∈ S.val := stage.symm ▸ gIn
  have rS : z.val ∈ S.val := stage.symm ▸ hr
  have solve := bounded_set_absolute tr solvesTable_bounded ![⋃ˢ C,C,γ,z]
  have env : Subtype.val ∘ ![⋃ˢ C,C,γ,z] = ![⋃ˢ C.val,C.val,γ.val,z.val] := by
    funext i
    fin_cases i
    · exact w
    all_goals rfl
  rw [env] at solve
  exact (located_bad_eval C γ).mpr ⟨α,wS,cS,gS,z,rS,fun good =>
    failure ((solvesTable_defines.iff _).mp (solve.mp ((solvesTable_defines.iff _).mpr good)))⟩

end OpenTuring.Theory.I0.Iteration.InverseReflection
