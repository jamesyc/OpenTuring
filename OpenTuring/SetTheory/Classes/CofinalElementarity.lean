/-
Copyright (c) 2026 James Chang

Use of this source code is governed by an MIT-style license that can be
found in the LICENSE file at the root of this repository.

SPDX-License-Identifier: MIT
-/
module
public import OpenTuring.SetTheory.Rank.FoundationCollection
public import Foundation.FirstOrder.Tarski.HierarchicalDefinability.Basic

@[expose] public section
namespace OpenTuring.SetTheory.CofinalElementarity

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Rank (boundedCollection_of_zf)
open scoped FFL.FirstOrder.Bounding

private abbrev Bounds := ℬ[∈, ℒₛₑₜ]

/-- A witness set can be enlarged without losing the witnesses it
contains. Both clauses apply in every model of ZF. -/
private structure WitnessSet {n : Nat} (φ : SetTheorySemisentence n)
    (body : SetTheorySemisentence (n + 1)) : Prop where
  monotone : ∀ (M : Type) [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙],
    ∀ (v : Fin n → M) (A B : M), A ⊆ B → body.Evalb (A :> v) → body.Evalb (B :> v)
  reads : ∀ (M : Type) [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙],
    ∀ v : Fin n → M, φ.Evalb v ↔ ∃ A : M, body.Evalb (A :> v)

private def swapWitness {n : Nat} (body : SetTheorySemisentence (n + 1 + 1)) :
    SetTheorySemisentence (n + 1 + 1) :=
  (Rew.subst (Semiterm.bvar ∘ (1 :> 0 :> fun i : Fin n => i.succ.succ))) ▹ body

private theorem swapWitness_eval {M : Type} [SetStructure M] {n : Nat}
    (body : SetTheorySemisentence (n + 1 + 1)) (v : Fin n → M) (x A : M) :
    (swapWitness body).Evalb (x :> A :> v) ↔ body.Evalb (A :> x :> v) := by
  simp only [swapWitness, Semiformula.Evalb.eq_1, Semiformula.eval_substs]
  have values : Semiterm.val (L := ℒₛₑₜ) (x :> A :> v) Empty.elim ∘
      (Semiterm.bvar ∘ (1 :> 0 :> fun i : Fin n => i.succ.succ)) = A :> x :> v := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> rfl
  rw [values]

private theorem collected_bounds {M : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    {n : Nat} (body : SetTheorySemisentence (n + 1 + 1)) (v : Fin n → M) (D : M)
    (each : ∀ x ∈ D, ∃ B : M, body.Evalb (B :> x :> v)) :
    ∃ pool : M, ∀ x ∈ D, ∃ B ∈ pool, body.Evalb (B :> x :> v) := by
  let args : Fin (n + 1 + 1) → SetTheorySemiterm M 2 := #1 :> #0 :> fun i => &(v i)
  have defined : ℒₛₑₜ-relation[M] (fun x B => body.Evalb (B :> x :> v)) := by
    refine ⟨(Rew.embSubsts args) ▹ body, fun e => ?_⟩
    rw [Semiformula.eval_embSubsts]
    have values : Semiterm.val e id ∘ args = e 1 :> e 0 :> v := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> rfl
    rw [values]
  obtain ⟨pool, contains⟩ := boundedCollection_of_zf _ defined D
  exact ⟨pool, fun x hx => contains x hx (each x hx)⟩

/-- Each successor level of the existential hierarchy has a
lower universal formula with one extra parameter for a witness set. -/
private theorem sigma_witness_set {s n : Nat} {φ : SetTheorySemisentence n}
    (formed : Bounds.Hierarchy 𝚺 (s + 1) φ) :
    ∃ body, Bounds.Hierarchy 𝚷 s body ∧ WitnessSet φ body := by
  refine Bounding.Hierarchy.sigma_succ_induction
    (P := fun n φ => ∃ body : SetTheorySemisentence (n + 1),
      Bounds.Hierarchy 𝚷 s body ∧ WitnessSet φ body) ?_ ?_ ?_ ?_ ?_ ?_ n φ formed
  · intro k atom h
    refine ⟨Rew.bShift ▹ atom, h.rew Rew.bShift, ⟨?_, ?_⟩⟩
    · intro M _ _ _ v A B included found
      simpa using found
    · intro M _ _ _ v
      simp
  · intro k p q _ _ hp hq
    obtain ⟨P, shapedP, left⟩ := hp
    obtain ⟨Q, shapedQ, right⟩ := hq
    refine ⟨P ⋏ Q, shapedP.and shapedQ, ⟨?_, ?_⟩⟩
    · intro M _ _ _ v A B included found
      simp only [Semiformula.Evalb.eq_1, LogicalConnective.HomClass.map_and] at found ⊢
      exact ⟨left.monotone M v A B included found.1, right.monotone M v A B included found.2⟩
    · intro M _ _ _ v
      simp only [Semiformula.Evalb.eq_1, LogicalConnective.HomClass.map_and]
      constructor
      · rintro ⟨atP, atQ⟩
        obtain ⟨A, first⟩ := (left.reads M v).mp atP
        obtain ⟨B, second⟩ := (right.reads M v).mp atQ
        exact ⟨A ∪ B, left.monotone M v A _ (subset_union_left A B) first,
          right.monotone M v B _ (subset_union_right A B) second⟩
      · rintro ⟨A, atP, atQ⟩
        exact ⟨(left.reads M v).mpr ⟨A, atP⟩, (right.reads M v).mpr ⟨A, atQ⟩⟩
  · intro k p q _ _ hp hq
    obtain ⟨P, shapedP, left⟩ := hp
    obtain ⟨Q, shapedQ, right⟩ := hq
    refine ⟨P ⋎ Q, shapedP.or shapedQ, ⟨?_, ?_⟩⟩
    · intro M _ _ _ v A B included found
      simp only [Semiformula.Evalb.eq_1, LogicalConnective.HomClass.map_or] at found ⊢
      exact found.imp (left.monotone M v A B included) (right.monotone M v A B included)
    · intro M _ _ _ v
      simp only [Semiformula.Evalb.eq_1, LogicalConnective.HomClass.map_or, left.reads M v, right.reads M v]
      change ((∃ A : M, P.Evalb (A :> v)) ∨ ∃ A : M, Q.Evalb (A :> v)) ↔
        ∃ A : M, P.Evalb (A :> v) ∨ Q.Evalb (A :> v)
      exact exists_or.symm
  · intro R guard k t p _ hp
    change R ∈ ({Semiformula.Operator.Mem.mem} : Set (Semiformula.Operator ℒₛₑₜ 2)) at guard
    have eq : R = Semiformula.Operator.Mem.mem := Set.mem_singleton_iff.mp guard
    subst R
    obtain ⟨P, shaped, witness⟩ := hp
    refine ⟨Semiformula.ballMem (Rew.bShift t) (swapWitness P), ?_, ⟨?_, ?_⟩⟩
    · exact Bounding.Hierarchy.ball (by rfl) (Rew.positive_iff.mpr ⟨_, rfl⟩) (shaped.rew _)
    · intro M _ _ _ v A B included found
      simp only [Semiformula.Evalb.eq_1, Semiformula.eval_ballMem, Semiterm.val_bShift, swapWitness_eval] at found ⊢
      exact fun x hx => witness.monotone M (x :> v) A B included (found x hx)
    · intro M _ _ _ v
      change (Semiformula.ballMem t p).Evalb v ↔ _
      simp only [Semiformula.Evalb.eq_1, Semiformula.eval_ballMem, Semiterm.val_bShift, swapWitness_eval]
      constructor
      · intro each
        obtain ⟨pool, collected⟩ := collected_bounds P v _ fun x hx => (witness.reads M (x :> v)).mp (each x hx)
        refine ⟨⋃ˢ pool, fun x hx => ?_⟩
        obtain ⟨A, ha, proof⟩ := collected x hx
        exact witness.monotone M (x :> v) A _ (subset_sUnion_of_mem ha) proof
      · rintro ⟨A, each⟩ x hx
        exact (witness.reads M (x :> v)).mpr ⟨A, each x hx⟩
  · intro R guard k t p _ hp
    change R ∈ ({Semiformula.Operator.Mem.mem} : Set (Semiformula.Operator ℒₛₑₜ 2)) at guard
    have eq : R = Semiformula.Operator.Mem.mem := Set.mem_singleton_iff.mp guard
    subst R
    obtain ⟨P, shaped, witness⟩ := hp
    refine ⟨Semiformula.bexsMem (Rew.bShift t) (swapWitness P), ?_, ⟨?_, ?_⟩⟩
    · exact Bounding.Hierarchy.bexs (by rfl) (Rew.positive_iff.mpr ⟨_, rfl⟩) (shaped.rew _)
    · intro M _ _ _ v A B included found
      simp only [Semiformula.Evalb.eq_1, Semiformula.eval_bexsMem, Semiterm.val_bShift, swapWitness_eval] at found ⊢
      obtain ⟨x, hx, proof⟩ := found
      exact ⟨x, hx, witness.monotone M (x :> v) A B included proof⟩
    · intro M _ _ _ v
      change (Semiformula.bexsMem t p).Evalb v ↔ _
      simp only [Semiformula.Evalb.eq_1, Semiformula.eval_bexsMem, Semiterm.val_bShift, swapWitness_eval]
      constructor
      · rintro ⟨x, hx, proof⟩
        obtain ⟨A, bound⟩ := (witness.reads M (x :> v)).mp proof
        exact ⟨A, x, hx, bound⟩
      · rintro ⟨A, x, hx, proof⟩
        exact ⟨x, hx, (witness.reads M (x :> v)).mpr ⟨A, proof⟩⟩
  · intro k p _ hp
    obtain ⟨P, shaped, witness⟩ := hp
    refine ⟨Semiformula.bexsMem #0 (swapWitness P), ?_, ⟨?_, ?_⟩⟩
    · exact Bounding.Hierarchy.bexs (by rfl) (Rew.positive_iff.mpr ⟨_, rfl⟩) (shaped.rew _)
    · intro M _ _ _ v A B included found
      simp only [Semiformula.Evalb.eq_1, Semiformula.eval_bexsMem, Semiterm.val_bvar, Matrix.cons_val_zero,
        swapWitness_eval] at found ⊢
      obtain ⟨x, hx, proof⟩ := found
      exact ⟨x, included _ hx, witness.monotone M (x :> v) A B included proof⟩
    · intro M _ _ _ v
      simp only [Semiformula.Evalb.eq_1, Semiformula.eval_ex, Semiformula.eval_bexsMem, Semiterm.val_bvar,
        Matrix.cons_val_zero, swapWitness_eval]
      constructor
      · rintro ⟨x, proof⟩
        obtain ⟨A, bound⟩ := (witness.reads M (x :> v)).mp proof
        exact ⟨insert x A, x, mem_insert.mpr (.inl rfl),
          witness.monotone M (x :> v) A _ (fun y hy => mem_insert.mpr (.inr hy)) bound⟩
      · rintro ⟨A, x, _, proof⟩
        exact ⟨x, (witness.reads M (x :> v)).mpr ⟨A, proof⟩⟩

private def restrictWitness {n : Nat} (φ : SetTheorySemisentence (n + 1)) :
    SetTheorySemisentence (n + 1) :=
  Semiformula.bexsMem #0
    ((Rew.subst (Semiterm.bvar ∘ (0 :> fun i : Fin n => i.succ.succ))) ▹ φ)

private theorem restrictWitness_eval {M : Type} [SetStructure M] {n : Nat}
    (φ : SetTheorySemisentence (n + 1)) (v : Fin n → M) (B : M) :
    (restrictWitness φ).Evalb (B :> v) ↔ ∃ y ∈ B, φ.Evalb (y :> v) := by
  simp only [restrictWitness, Semiformula.Evalb.eq_1, Semiformula.eval_bexsMem, Semiterm.val_bvar,
    Matrix.cons_val_zero, Semiformula.eval_substs]
  apply exists_congr fun y => and_congr_right fun _ => ?_
  have values : Semiterm.val (L := ℒₛₑₜ) (y :> B :> v) Empty.elim ∘
      (Semiterm.bvar ∘ (0 :> fun i : Fin n => i.succ.succ)) = y :> v := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [values]

private theorem restrictWitness_hierarchy {s n : Nat} {φ : SetTheorySemisentence (n + 1)}
    (formed : Bounds.Hierarchy 𝚷 s φ) : Bounds.Hierarchy 𝚷 s (restrictWitness φ) :=
  Bounding.Hierarchy.bexs (by rfl) (Rew.positive_iff.mpr ⟨_, rfl⟩) (formed.rew _)

private theorem finite_hierarchy {n : Nat} (φ : SetTheorySemisentence n) :
    ∃ s, Bounds.Hierarchy 𝚺 s φ ∧ Bounds.Hierarchy 𝚷 s φ := by
  induction φ using Semiformula.rec' with
  | hverum | hfalsum | hrel | hnrel => exact ⟨0, by simp, by simp⟩
  | hand φ ψ ihφ ihψ =>
    obtain ⟨a, hp, pp⟩ := ihφ
    obtain ⟨b, hq, pq⟩ := ihψ
    exact ⟨max a b, (hp.mono (le_max_left _ _)).and (hq.mono (le_max_right _ _)),
      (pp.mono (le_max_left _ _)).and (pq.mono (le_max_right _ _))⟩
  | hor φ ψ ihφ ihψ =>
    obtain ⟨a, hp, pp⟩ := ihφ
    obtain ⟨b, hq, pq⟩ := ihψ
    exact ⟨max a b, (hp.mono (le_max_left _ _)).or (hq.mono (le_max_right _ _)),
      (pp.mono (le_max_left _ _)).or (pq.mono (le_max_right _ _))⟩
  | hall p ih =>
    obtain ⟨s, _, h⟩ := ih
    have all := (h.accum 𝚷).all
    exact ⟨s + 2, all.accum 𝚺, all.accum 𝚷⟩
  | hexs p ih =>
    obtain ⟨s, h, _⟩ := ih
    have exs := (h.accum 𝚺).exs
    exact ⟨s + 2, exs.accum 𝚺, exs.accum 𝚷⟩

/-- A cofinal map between ZF models that preserves bounded formulas
preserves every membership-language formula. -/
theorem cofinal_elementary {M N : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
    [SetStructure N] [Nonempty N] [N↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (j : M → N)
    (cofinal : ∀ y : N, ∃ x : M, y ∈ j x)
    (bounded : ∀ {n : Nat} {φ : SetTheorySemisentence n}, ℬ[∈, ℒₛₑₜ].Closure φ →
      ∀ v : Fin n → M, φ.Evalb v ↔ φ.Evalb (j ∘ v))
    {n : Nat} (φ : SetTheorySemisentence n) (v : Fin n → M) :
    φ.Evalb v ↔ φ.Evalb (j ∘ v) := by
  have preserves (s : Nat) : ∀ (Γ : Polarity) (k : Nat) (ψ : SetTheorySemisentence k),
      Bounds.Hierarchy Γ s ψ → ∀ v : Fin k → M, ψ.Evalb v ↔ ψ.Evalb (j ∘ v) := by
    induction s with
    | zero =>
      intro Γ k ψ h env
      exact bounded (Bounding.Hierarchy.zero_iff_bounded.mp h) env
    | succ s ih =>
      have sigma (k : Nat) (ψ : SetTheorySemisentence k) (h : Bounds.Hierarchy 𝚺 (s + 1) ψ)
          (env : Fin k → M) : ψ.Evalb env ↔ ψ.Evalb (j ∘ env) := by
        obtain ⟨p, level, witness⟩ := sigma_witness_set h
        constructor
        · intro truth
          obtain ⟨A, found⟩ := (witness.reads M env).mp truth
          have args : j ∘ (A :> env) = j A :> j ∘ env := by
            funext i
            cases i using Fin.cases <;> rfl
          exact (witness.reads N (j ∘ env)).mpr ⟨j A, args ▸ (ih 𝚷 _ p level _).mp found⟩
        · intro truth
          obtain ⟨A, found⟩ := (witness.reads N (j ∘ env)).mp truth
          obtain ⟨B, includes⟩ := cofinal A
          have args : j ∘ (B :> env) = j B :> j ∘ env := by
            funext i
            cases i using Fin.cases <;> rfl
          have boundedTruth := (restrictWitness_eval p (j ∘ env) (j B)).mpr ⟨A, includes, found⟩
          have back := (ih 𝚷 _ (restrictWitness p) (restrictWitness_hierarchy level) (B :> env)).mpr
            (args.symm ▸ boundedTruth)
          obtain ⟨A, _, witnessAt⟩ := (restrictWitness_eval p env B).mp back
          exact (witness.reads M env).mpr ⟨A, witnessAt⟩
      intro Γ k ψ h env
      cases Γ with
      | sigma => exact sigma k ψ h env
      | pi => simpa using not_congr (sigma k (∼ψ) h.neg env)
  obtain ⟨s, h, _⟩ := finite_hierarchy φ
  exact preserves s 𝚺 n φ h v

end OpenTuring.SetTheory.CofinalElementarity
