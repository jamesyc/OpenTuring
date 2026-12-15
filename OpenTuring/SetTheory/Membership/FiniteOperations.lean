module
public import OpenTuring.SetTheory.Membership.Context

/-! Adjoining and removing one element, independently of any base theory. -/
@[expose] public section

namespace OpenTuring.SetTheory.Membership
open OpenTuring.Logic.FirstOrder.Internal

variable {V : Type u} {E : V → V → Prop}

def Adjoin (E : V → V → Prop) (a x result : V) : Prop :=
  ∀ y, E y result ↔ E y a ∨ y = x

def Remove (E : V → V → Prop) (a x result : V) : Prop :=
  ∀ y, E y result ↔ E y a ∧ y ≠ x

theorem Adjoin.unique (extensional : Extensional E) {a x b c : V}
    (first : Adjoin E a x b) (second : Adjoin E a x c) : b = c :=
  extensional b c (fun y => (first y).trans (second y).symm)

theorem Adjoin.eq_of_mem (extensional : Extensional E) {a x b : V}
    (extension : Adjoin E a x b) (member : E x a) : b = a := by
  apply extensional b a
  intro y
  rw [extension y]
  exact ⟨fun h => h.elim id (fun same => same ▸ member), Or.inl⟩

theorem Remove.unique (extensional : Extensional E) {a x b c : V}
    (first : Remove E a x b) (second : Remove E a x c) : b = c :=
  extensional b c (fun y => (first y).trans (second y).symm)

theorem Adjoin.remove_new (extensional : Extensional E) {a x b removed : V}
    (extension : Adjoin E a x b) (fresh : ¬E x a) (removal : Remove E b x removed) :
    removed = a := by
  apply extensional removed a
  intro y
  constructor
  · intro hy
    obtain ⟨member, ne⟩ := (removal y).mp hy
    exact ((extension y).mp member).elim id (fun same => (ne same).elim)
  · intro hy
    exact (removal y).mpr ⟨(extension y).mpr (.inl hy), fun same => fresh (same ▸ hy)⟩

theorem Adjoin.remove_other {a x b y removed part : V} (extension : Adjoin E a x b)
    (different : y ≠ x) (removal : Remove E b y removed) (oldRemoval : Remove E a y part) :
    Adjoin E part x removed := by
  intro z
  constructor
  · intro hz
    obtain ⟨member, ne⟩ := (removal z).mp hz
    rcases (extension z).mp member with old | same
    · exact .inl ((oldRemoval z).mpr ⟨old, ne⟩)
    · exact .inr same
  · intro hz
    rcases hz with old | same
    · obtain ⟨member, ne⟩ := (oldRemoval z).mp old
      exact (removal z).mpr ⟨(extension z).mpr (.inl member), ne⟩
    · exact (removal z).mpr ⟨(extension z).mpr (.inr same),
        fun eq => different (eq.symm.trans same)⟩

theorem Adjoin.injective_of_fresh (extensional : Extensional E) {a b x result : V}
    (first : Adjoin E a x result) (second : Adjoin E b x result)
    (freshA : ¬E x a) (freshB : ¬E x b) : a = b := by
  apply extensional a b
  intro y
  constructor
  · intro hy
    exact ((second y).mp ((first y).mpr (.inl hy))).elim id
      (fun same => (freshA (same ▸ hy)).elim)
  · intro hy
    exact ((first y).mp ((second y).mpr (.inl hy))).elim id
      (fun same => (freshB (same ▸ hy)).elim)


end OpenTuring.SetTheory.Membership
