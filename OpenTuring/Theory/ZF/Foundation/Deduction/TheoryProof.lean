module
public import OpenTuring.Theory.ZF.Foundation.Deduction.SequentCalculus
public import OpenTuring.Theory.ZF.Source.Axioms
public import OpenTuring.Logic.Membership.Deduction

open OpenTuring.Logic.Membership
@[expose] public section
namespace OpenTuring.SetTheory.Representation.FoundationBridge
open OpenTuring.Logic.Membership
open OpenTuring.Theory.ZF
open OpenTuring.Logic.Membership.Foundation
open FFL FFL.FirstOrder

theorem sourceTheorems_finite (ps : List OpenTuring.Logic.Membership.Formula)
 (hs : ∀ p ∈ ps, OpenTuring.Theory.ZF.Provable p) :
 ∃ Δ : Context, (∀ a ∈ Δ, OpenTuring.Theory.ZF.Axiom a) ∧
 (∀ p ∈ ps, ND (.seq Δ p)) := by
 induction ps with
 | nil => exact ⟨[],by simp,by simp⟩
 | cons p ps ih =>
   obtain ⟨Γ,hΓ,hp⟩ := hs p (by simp)
   obtain ⟨Δ,hΔ,hps⟩ := ih (fun q hq => hs q (by simp [hq]))
   refine ⟨Γ++Δ,?_,?_⟩
   · intro a ha
     rcases List.mem_append.mp ha with ha | ha
     · exact hΓ a ha
     · exact hΔ a ha
   · intro q hq
     rcases List.mem_cons.mp hq with rfl | hq
     · exact ND.wk (fun a ha => List.mem_append_left Δ ha) hp
     · exact ND.wk (fun a ha => List.mem_append_right Γ ha) (hps q hq)

/-- Full actual-library proof object to source theorem, conditional only on
proved translations of the actual source theory axioms. -/
theorem foundation_source_theorem {T : Theory Language.set} {p : FFL.FirstOrder.Sentence Language.set}
 (h : T ⊢ p)
 (hs : ∀ a ∈ T, OpenTuring.Theory.ZF.Provable (toSource (a : Proposition Language.set))) :
 OpenTuring.Theory.ZF.Provable (toSource (p : Proposition Language.set)) := by
 classical
 obtain ⟨Γ,hΓ,⟨hd⟩⟩ := Theory.Proof.provable_iff.mp h
 let ps := Γ.toList.map (fun (a : FFL.FirstOrder.Sentence Language.set) => toSource (a : Proposition Language.set))
 have hp : ∀ q ∈ ps, OpenTuring.Theory.ZF.Provable q := by
   intro q hq
   obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
   exact hs a (hΓ a (by simpa using ha))
 obtain ⟨Δ,hΔ,hps⟩ := sourceTheorems_finite ps hp
 refine ⟨Δ,hΔ,?_⟩
 apply external_theory_proof (S := LK.Sequent.embed Γ)
 · simpa [add_comm, Multiset.tilde_def, Semiformula.neg_eq] using hd
 · intro a ha
   change a ∈ Γ.map Rewriting.emb at ha
   obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp ha
   apply hps
   exact List.mem_map.mpr ⟨b,by simpa using hb,rfl⟩

end OpenTuring.SetTheory.Representation.FoundationBridge
