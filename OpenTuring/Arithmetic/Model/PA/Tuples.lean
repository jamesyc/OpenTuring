/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See OpenTuring/NOTICE.md.
-/
module
public import OpenTuring.Arithmetic.Model.PA.Pairing
public import OpenTuring.FirstOrder.Definability.FiniteLists

/-! Definable finite tuples in PA models. -/

@[expose] public section
namespace OpenTuring.Arithmetic.Model
open OpenTuring.FirstOrder
open _root_.FirstOrder _root_.FirstOrder.Language
open ParameterVector

/-- Pack a finite tuple `Fin n → A` into a single element of `A` using right-nested `cPairA`. -/
noncomputable def packFinA (A : Type*) [L_arith.Structure A] : {n : ℕ} → (Fin n → A) → A
  | 0, _ => zeroA A
  | _ + 1, f => cPairA A (f 0) (packFinA A (fun i => f i.succ))

/-- Unpack a finite tuple `Fin n → A` from a single element of `A` using `cFstA`/`cSndA`. -/
noncomputable def unpackFinA (A : Type*) [L_arith.Structure A] : (n : ℕ) → A → Fin n → A
  | 0, _ => Fin.elim0
  | n + 1, z => Fin.cons (cFstA A z) (unpackFinA A n (cSndA A z))

theorem pa_unpackFin_packFin {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA) :
    ∀ {n : ℕ} (f : Fin n → A), unpackFinA A n (packFinA A f) = f := by
  intro n f
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [unpackFinA, packFinA, cFstA, pa_cUnpair_cPair hPA]
    · simp only [unpackFinA, packFinA, Fin.cons_succ, cSndA]
      rw [(Prod.ext_iff.mp (pa_cUnpair_cPair hPA (f 0) (packFinA A fun k => f k.succ))).2]
      exact congrFun (ih (fun k => f k.succ)) j

variable {A : Type*} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

omit hPA in
noncomputable def iterSndA (A : Type*) [L_arith.Structure A] : ℕ → A → A
  | 0, z => z
  | n + 1, z => iterSndA A n (cSndA A z)

theorem pa_definableFun1_iterSndA (n : ℕ) : FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => (iterSndA A n) (arguments 0)) := by
  induction n with
  | zero => exact (FiniteDefinableFunction.proj 0)
  | succ n ih => exact ih.comp (pa_definableFun1_cSnd hPA)

theorem pa_definableFun1_unpackFinA {n : ℕ} (i : Fin n) :
    FiniteDefinableFunction L_arith A (fun arguments : Fin 1 → A => (fun z => unpackFinA A n z i) (arguments 0)) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [unpackFinA] using pa_definableFun1_cFst hPA
    · simpa [unpackFinA] using (ih j).comp
        (f := fun z => unpackFinA A n z j) (pa_definableFun1_cSnd hPA)

theorem pa_packFinA_unpackFinA_iff :
    ∀ {n : ℕ} (z : A), z = packFinA A (unpackFinA A n z) ↔ iterSndA A n z = zeroA A
  | 0, z => by simp [packFinA, iterSndA]
  | n + 1, z => by
    simp only [packFinA, unpackFinA, Fin.cons_zero, Fin.cons_succ, iterSndA]
    constructor
    · intro h
      have hpair := congrArg (cSndA A) h
      have h2 : cSndA A z = packFinA A (unpackFinA A n (cSndA A z)) := by
        calc cSndA A z
            = cSndA A (cPairA A (cFstA A z) (packFinA A (unpackFinA A n (cSndA A z)))) := hpair
          _ = packFinA A (unpackFinA A n (cSndA A z)) :=
              (Prod.ext_iff.mp (pa_cUnpair_cPair hPA _ _)).2
      exact (pa_packFinA_unpackFinA_iff (cSndA A z)).mp h2
    · intro h
      have hsnd := (pa_packFinA_unpackFinA_iff (cSndA A z)).mpr h
      calc z = cPairA A (cFstA A z) (cSndA A z) := (pa_cPair_cUnpair hPA z).symm
        _ = cPairA A (cFstA A z) (packFinA A (unpackFinA A n (cSndA A z))) := by rw [← hsnd]

theorem pa_iterSndA_packFinA :
    ∀ {n : ℕ} (f : Fin n → A), iterSndA A n (packFinA A f) = zeroA A :=
  fun f => (pa_packFinA_unpackFinA_iff hPA _).mp (by rw [pa_unpackFin_packFin hPA])

end OpenTuring.Arithmetic.Model
