module
public import OpenTuring.SetTheory.Graphs.EndEmbedding
public import OpenTuring.SetTheory.Omega.ModelStructure

@[expose] public section
namespace OpenTuring.SetTheory.MembershipEndEmbedding
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.OmegaInterpretation
open OpenTuring.FirstOrder (DirectTranslation)
variable {V W : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [SetStructure W] [Nonempty W] [W↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (j : MembershipEndEmbedding V W)
local notation "f" => j.toEmbedding

/-- Transport an internally finite recursion witness, including every
entry the extension sees in that ground set. -/
private theorem map_result {bp : NaturalNumberRec.Blueprint 1} (c : NaturalNumberRec.Construction V bp)
    (d : NaturalNumberRec.Construction W bp) (a n : V) (hn : n ∈ (ω : V))
    (zero : f (c.zero ![a]) = d.zero ![f a])
    (step : ∀ i z, f (c.succ ![a] i z) = d.succ ![f a] (f i) (f z)) :
    f (c.result ![a] n) = d.result ![f a] (f n) := by
  obtain ⟨s,run,last⟩ := c.result_spec ![a] hn
  have fn := isFunction_iff.mp run.isFunction
  have lifted := j.map_function fn
  have target : d.CSeq ![f a] (f n) (f s) := by
    refine ⟨j.map_omega ▸ (j.mem_iff n ω).mpr hn, IsFunction.of_mem lifted,
      (domain_eq_of_mem_function lifted).trans ((congrArg f run.domain_eq).trans (j.map_succ n)), ?_, ?_⟩
    · have e := (j.edge_iff s 0 _).mpr run.zero
      simpa only [zero_def,j.map_empty,zero] using e
    · intro t ht z hit
      obtain ⟨i,_,b,_,rfl,rfl,entry⟩ := j.edge_origin fn hit
      have old := run.succ i ((j.mem_iff i n).mp ht) b entry
      simpa only [j.map_succ,step] using (j.edge_iff s _ _).mpr old
  exact (d.result_graph ![f a] _ _).mpr (.inl ⟨f s,target,(j.edge_iff s _ _).mpr last⟩)

theorem map_add (a n : V) (hn : n ∈ (ω : V)) : f (add a n) = add (f a) (f n) :=
  j.map_result addConstruction addConstruction a n hn rfl (fun _ z => j.map_succ z)

theorem map_mul (a n : V) (ha : a ∈ (ω : V)) (hn : n ∈ (ω : V)) : f (mul a n) = mul (f a) (f n) :=
  j.map_result mulConstruction mulConstruction a n hn j.map_empty (fun _ z => j.map_add z a ha)

local notation "I" => arithmeticTranslation.Model V
local notation "A" => arithmeticTranslation.Model W

noncomputable def numbers : I ≃ A := by
  let g (x : I) : A := ⟨f x.val,(domain_eval _).mpr (j.map_omega ▸ (j.mem_iff _ _).mpr (model_mem_omega x))⟩
  apply Equiv.ofBijective g
  constructor
  · intro x y eq
    exact DirectTranslation.Model.ext (j.toEmbedding.injective (congrArg DirectTranslation.Model.val eq))
  · intro y
    obtain ⟨x,hx,eq⟩ := (j.mem_image_iff y.val ω).mp (j.map_omega.symm ▸ model_mem_omega y)
    exact ⟨⟨x,(domain_eval _).mpr hx⟩,DirectTranslation.Model.ext eq.symm⟩

theorem numbers_val (x : I) : (j.numbers x).val = f x.val := rfl

private theorem symm_val (y : A) : f (j.numbers.symm y).val = y.val :=
  congrArg DirectTranslation.Model.val (j.numbers.apply_symm_apply y)

private theorem numbers_structure :
    Tarski.Structure.ofEquiv (L := ℒₒᵣ) j.numbers = FFL.FirstOrder.Arithmetic.standardModel A := by
  apply Tarski.Structure.ext
  · funext k op v
    change j.numbers (Tarski.Structure.func op (j.numbers.symm ∘ v)) = _
    apply DirectTranslation.Model.ext
    rw [j.numbers_val]
    cases op with
    | zero =>
      change f (0 : I).val = (0 : A).val
      simpa only [val_zero,zero_def] using j.map_empty
    | one =>
      change f (1 : I).val = (1 : A).val
      simp only [val_one,one_def',j.map_singleton,j.map_empty]
    | add =>
      change f ((j.numbers.symm (v 0) + j.numbers.symm (v 1) : I).val) = (v 0 + v 1 : A).val
      rw [val_add,val_add,j.map_add _ _ (model_mem_omega _),j.symm_val,j.symm_val]
    | mul =>
      change f ((j.numbers.symm (v 0) * j.numbers.symm (v 1) : I).val) = (v 0 * v 1 : A).val
      rw [val_mul,val_mul,j.map_mul _ _ (model_mem_omega _) (model_mem_omega _),j.symm_val,j.symm_val]
  · funext k r v
    apply propext
    rw [Tarski.Structure.ofEquiv_rel]
    cases r with
    | eq => exact j.numbers.symm.injective.eq_iff
    | lt =>
      change (j.numbers.symm (v 0) < j.numbers.symm (v 1)) ↔ v 0 < v 1
      rw [lt_iff_mem,lt_iff_mem,← j.mem_iff (j.numbers.symm (v 0)).val (j.numbers.symm (v 1)).val,
        j.symm_val,j.symm_val]

include j in
theorem arithmetic_iff (φ : ArithmeticSentence) :
    V↓[ℒₛₑₜ] ⊧ arithmeticTranslation.translate φ ↔ W↓[ℒₛₑₜ] ⊧ arithmeticTranslation.translate φ := by
  rw [DirectTranslation.Model.translate_iff, DirectTranslation.Model.translate_iff,
    interpreted_structure_eq_standard (V := V), interpreted_structure_eq_standard (V := W)]
  have equiv := Tarski.Structure.ElementaryEquiv.ofEquiv (L := ℒₒᵣ) j.numbers
  rw [j.numbers_structure] at equiv
  exact equiv.models

end OpenTuring.SetTheory.MembershipEndEmbedding
