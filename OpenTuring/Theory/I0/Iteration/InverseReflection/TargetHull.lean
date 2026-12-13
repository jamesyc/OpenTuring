module
public import OpenTuring.Theory.I0.Iteration.InverseReflection.Hull
public import OpenTuring.Theory.I0.Iteration.InverseReflection.HullRange

public section

open OpenTuring.SetTheory.Classes (relativeConstructibleStage stages_transitive)

open OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation OpenTuring.SetTheory.Recursion

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.Theory.I0.Iteration.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.Theory.I0.Iteration OpenTuring.SetTheory.Graphs OpenTuring.SetTheory.RelativeHierarchy OpenTuring.FirstOrder.MembershipFragment OpenTuring.SetTheory.Collapse

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun a b : V => a ∈ b)
attribute [local instance] stageSetStructure

/-- The collapse preserves any fixed formula with the carrier and a
named parameter fixed by the frozen maps. -/
theorem collapse_test_of_hull {D H A C γ chart J : V} (trD : IsTransitive D)
    (sub : H ⊆ D) (cH : C ∈ H) (small : IsTransitive A) (large : IsTransitive C)
    (omega : (ω : V) ∈ A) (γA : γ ∈ A) (fn : J ∈ C ^ A) (γfixed : value J γ = γ)
    (carrier : H ∩ C = range J) (mem : ∀ a ∈ A, ∀ b ∈ A, a ∈ b ↔ value J a ∈ value J b)
    (chartFn : chart ∈ H ^ A) (onto : range chart = H)
    (elementary : let lift (x : Domain E H) : Domain E D := ⟨x.val,sub _ x.property⟩
      ∀ {n : Nat} (φ : Formula n) (v : Fin n → Domain E H), φ.eval (domainMem H) v ↔ φ.eval (domainMem D) (lift ∘ v))
    [liveD : Nonempty (Domain E D)] [zf : (Domain E D)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (φ : Formula 2) (gD : γ ∈ D)
    (bad : φ.eval (domainMem D) (![⟨C,sub _ cH⟩,⟨γ,gD⟩] : Fin 2 → Domain E D)) :
    ∃ (T : V) (tr : IsTransitive T) (c a : Domain E T), c.val = A ∧ a.val = γ ∧ (ω : V) ∈ T ∧
      (letI : Nonempty (Domain E T) := ⟨c⟩; (Domain E T)↓[ℒₛₑₜ] ⊧* 𝗭𝗙) ∧
      φ.eval (domainMem T) ![c,a] := by
  obtain ⟨T,g,collapse,_,_,e,reads,truth⟩ := collapse_elementary_hull sub trD chartFn onto elementary
  obtain ⟨gC,fixed⟩ := collapse_inverse_carrier small large collapse cH fn carrier mem
  have img : γ ∈ range J := γfixed ▸ mem_range_of_kpair_mem (function_value_entry fn γA)
  have γH := (mem_inter_iff.mp (carrier.symm ▸ img)).1
  let c : Domain E H := ⟨C,cH⟩
  let a : Domain E H := ⟨γ,γH⟩
  letI := IsFunction.of_mem collapse.function
  have atC : (e c).val = A := (value_of_entry (reads c)).symm.trans gC
  have sg := fixed γ γA
  rw [γfixed] at sg
  have atγ : (e a).val = γ := (value_of_entry (reads a)).symm.trans sg
  let lifted (x : Domain E H) : Domain E D := ⟨x.val,sub _ x.property⟩
  letI : Nonempty (Domain E T) := ⟨e c⟩
  letI : (Domain E T)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := ⟨fun σ hσ => by
    have transfer := truth (lower σ id Empty.elim) (![] : Fin 0 → Domain E H)
    change (lower σ id Empty.elim).eval (domainMem D) (lifted ∘ ![]) ↔ (lower σ id Empty.elim).eval (domainMem T) (e ∘ ![]) at transfer
    rw [show lifted ∘ (![] : Fin 0 → Domain E H) = ![] from Subsingleton.elim _ _,
      show (e : Domain E H → Domain E T) ∘ (![] : Fin 0 → Domain E H) = ![] from Subsingleton.elim _ _] at transfer
    exact (closed_eval (V := Domain E T) σ).mp (transfer.mp ((closed_eval (V := Domain E D) σ).mpr (Theory.models _ 𝗭𝗙 hσ)))⟩
  let law := φ
  have copy := truth law (![c,a] : Fin 2 → Domain E H)
  change law.eval (domainMem D) (lifted ∘ ![c,a]) ↔ law.eval (domainMem T) (e ∘ ![c,a]) at copy
  have src : lifted ∘ ![c,a] = (![⟨C,sub _ cH⟩,⟨γ,gD⟩] : Fin 2 → Domain E D) := by funext i; fin_cases i <;> rfl
  have dst : (e : Domain E H → Domain E T) ∘ ![c,a] = ![e c,e a] := by funext i; fin_cases i <;> rfl
  rw [src,dst] at copy
  exact ⟨T,collapse.transitive,e c,e a,atC,atγ,
    collapse.transitive.transitive A (atC ▸ (e c).property) (ω : V) omega,inferInstance,copy.mp bad⟩

theorem bad_stage_of_test {A γ T : V} (small : IsTransitive A)
    (trT : IsTransitive T) (omegaT : (ω : V) ∈ T) (c a : Domain E T)
    (atC : c.val = A) (atγ : a.val = γ)
    (zfT : letI : Nonempty (Domain E T) := ⟨c⟩; (Domain E T)↓[ℒₛₑₜ] ⊧* 𝗭𝗙)
    (bad : (lower locatedBadDef id Empty.elim).eval (domainMem T) ![c,a]) :
    ∃ δ : Ordinal V, StageHasBadRule (⋃ˢ A) A γ (relativeConstructibleStage A δ.val) := by
  letI : Nonempty (Domain E T) := ⟨c⟩
  letI : (Domain E T)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := zfT
  let law := lower locatedBadDef id Empty.elim
  have see : law.eval (fun x y : Domain E T => x ∈ y) ![c,a] ↔ locatedBadDef.Evalb ![c,a] := by
    simpa only [law,Function.comp_id,Empty.eq_elim,Semiformula.Evalb.eq_1] using lower_eval locatedBadDef id Empty.elim ![c,a]
  let O := sep T IsOrdinal (IsOrdinal.defined (V := V)).to_definable
  have ordered : IsOrdinal (⋃ˢ O) := IsOrdinal.sUnion (fun x hx => (mem_sep_iff.mp hx).2)
  have bound (x : V) (hx : x ∈ T) (ox : IsOrdinal x) : x ∈ SetTheory.succ (⋃ˢ O) :=
    lt_of_le_of_lt (show ox.toOrdinal ≤ ordered.toOrdinal from subset_sUnion_of_mem (mem_sep_iff.mpr ⟨hx,ox⟩)) ordered.toOrdinal.lt_succ
  obtain ⟨δ,_,inW,inA,inγ,r,hr,failed⟩ := locate_from_zf_hull trT omegaT c a
    (atC.symm ▸ small) _ bound (see.mp bad)
  simp only [atC,atγ] at inW inA inγ hr failed
  exact ⟨δ,(stageHasBadRule_iff (stages_transitive A δ) inW inA inγ).mpr ⟨r,hr,failed⟩⟩

/-- The generic elementary range only needs to recover the carrier,
the length, and the bad-rule assertion. Its transitive collapse may be
used directly as a ZF hull, without a Jensen condensation theorem. -/
theorem smaller_stage_of_hull {D H A C γ chart J : V} (trD : IsTransitive D)
    (sub : H ⊆ D) (cH : C ∈ H) (small : IsTransitive A) (large : IsTransitive C)
    (omega : (ω : V) ∈ A) (γA : γ ∈ A) (fn : J ∈ C ^ A) (γfixed : value J γ = γ)
    (carrier : H ∩ C = range J) (mem : ∀ a ∈ A, ∀ b ∈ A, a ∈ b ↔ value J a ∈ value J b)
    (chartFn : chart ∈ H ^ A) (onto : range chart = H)
    (elementary : let lift (x : Domain E H) : Domain E D := ⟨x.val,sub _ x.property⟩
      ∀ {n : Nat} (φ : Formula n) (v : Fin n → Domain E H), φ.eval (domainMem H) v ↔ φ.eval (domainMem D) (lift ∘ v))
    [liveD : Nonempty (Domain E D)] [zf : (Domain E D)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    (gD : γ ∈ D)
    (bad : (lower locatedBadDef id Empty.elim).eval (domainMem D) (![⟨C,sub _ cH⟩,⟨γ,gD⟩] : Fin 2 → Domain E D)) :
    ∃ δ : Ordinal V, StageHasBadRule (⋃ˢ A) A γ (relativeConstructibleStage A δ.val) := by
  obtain ⟨T,trT,c,a,atC,atγ,omegaT,zfT,holds⟩ := collapse_test_of_hull trD sub cH small large
    omega γA fn γfixed carrier mem chartFn onto elementary _ gD bad
  exact bad_stage_of_test small trT omegaT c a atC atγ zfT holds

end OpenTuring.Theory.I0.Iteration.InverseReflection
