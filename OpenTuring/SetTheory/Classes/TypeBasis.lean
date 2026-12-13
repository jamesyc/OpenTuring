module
public import OpenTuring.SetTheory.Classes.TypeTower
public import OpenTuring.SetTheory.Classes.RepresentedSets
public import OpenTuring.SetTheory.Classes.FoundationElementarity

@[expose] public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Coding.FormulaWords

/-! Finite bases of native types. Each successor basis consists of the
existential characteristic tests for subsets of the previous finite basis.
The construction is symbolic and uses internal finite-set induction. -/
namespace OpenTuring.SetTheory.Classes.TypeBasis
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes
open OpenTuring.SetTheory.FiniteSets RepresentedSets TypeTower

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def Basis (d n m B : V) : Prop :=
  FiniteSet B ∧ (∀ X ∈ B, Represented d m X) ∧
    ∀ s t, Tuple d s m → Tuple d t m →
      (Same d n s t ↔ ∀ X ∈ B, s ∈ X ↔ t ∈ X)

instance basis_defined (d : V) : ℒₛₑₜ-relation₃ (Basis d) := by
  letI := tuple_defines (V := V) |>.to_definable
  unfold Basis
  definability

theorem atom_basis (d : V) {m : V} (hm : m ∈ (ω : V)) : ∃ B, Basis d 0 m B := by
  let make (p : V) := atom d m (kpair.π₁ p) (kpair.π₂ p)
  have makeDef : ℒₛₑₜ-function₁ make := by unfold make; definability
  let B := repl make makeDef (m ×ˢ m)
  have member (i j : V) (hi : i ∈ m) (hj : j ∈ m) : atom d m i j ∈ B := by
    apply (repl_spec makeDef).mpr
    refine ⟨⟨i,j⟩ₖ,mem_prod_iff.mpr ⟨i,hi,j,hj,rfl⟩,?_⟩
    simp [make]
  refine ⟨B,((finite_nat hm).product (finite_nat hm)).image make makeDef,?_,?_⟩
  · intro X hX
    obtain ⟨p,hp,rfl⟩ := (repl_spec makeDef).mp hX
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_prod_iff.mp hp
    simpa only [make,kpair.π₁_kpair,kpair.π₂_kpair] using (Represented.atom (d := d) hm hi hj)
  · intro s t st tt
    have sm : s ∈ tuples d m := (mem_tuples hm).mpr st
    have tm : t ∈ tuples d m := (mem_tuples hm).mpr tt
    rw [same_zero]
    constructor
    · rintro ⟨_,atomic⟩ X hX
      obtain ⟨p,hp,rfl⟩ := (repl_spec makeDef).mp hX
      obtain ⟨i,hi,j,hj,rfl⟩ := mem_prod_iff.mp hp
      have eq := atomic i (st.2.1.symm ▸ hi) j (st.2.1.symm ▸ hj)
      simpa [make,atom,mem_sep_iff,sm,tm] using eq
    · intro agrees
      refine ⟨compatible_of_tuples hm st tt,?_⟩
      intro i hi j hj
      have eq := agrees (atom d m i j) (member i j (st.2.1 ▸ hi) (st.2.1 ▸ hj))
      simpa only [atom,mem_sep_iff,sm,tm,true_and] using eq

noncomputable def signature (B s : V) : V := sep B (fun X => s ∈ X) (by definability)

theorem signature_match (B s X : V) (hX : X ∈ B) : s ∈ X ↔ X ∈ signature B s := by
  rw [signature,mem_sep_iff]
  exact ⟨fun h => ⟨hX,h⟩,And.right⟩

noncomputable def test (d m B T : V) : V := project d m (characteristic d (succ m) B T)

instance test_defined (d m B : V) : ℒₛₑₜ-function₁ (test d m B) := by unfold test; definability

theorem mem_test {d m B T s : V} (hm : m ∈ (ω : V)) :
    s ∈ test d m B T ↔ Tuple d s m ∧ ∃ x ∈ d, ∀ X ∈ B, (s ⁀' x) ∈ X ↔ X ∈ T := by
  rw [test,project,mem_sep_iff,mem_tuples hm]
  constructor
  · rintro ⟨st,x,xd,h⟩
    exact ⟨st,x,xd,(mem_sep_iff.mp h).2⟩
  · rintro ⟨st,x,xd,h⟩
    exact ⟨st,x,xd,mem_sep_iff.mpr ⟨(mem_tuples (ω_succ_closed hm)).mpr (st.append xd),h⟩⟩

theorem successor_basis {d n m B : V} (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V))
    (old : Basis d n (succ m) B) : ∃ C, Basis d (succ n) m C := by
  let make := test d m B
  have makeDef : ℒₛₑₜ-function₁ make := test_defined d m B
  let C := repl make makeDef (℘ B)
  have member (T : V) (sub : T ⊆ B) : test d m B T ∈ C :=
    (repl_spec makeDef).mpr ⟨T,mem_power_iff.mpr sub,rfl⟩
  refine ⟨C,old.1.power.image make makeDef,?_,?_⟩
  · intro X hX
    obtain ⟨T,_,rfl⟩ := (repl_spec makeDef).mp hX
    exact (represented_characteristic (ω_succ_closed hm) old.1 old.2.1 T).project hm
  · intro s t st tt
    constructor
    · intro same X hX
      obtain ⟨T,_,rfl⟩ := (repl_spec makeDef).mp hX
      obtain ⟨_,forth,back⟩ := (same_succ d hn s t).mp same
      constructor
      · intro hs
        obtain ⟨_,x,xd,desc⟩ := (mem_test hm).mp hs
        obtain ⟨y,yd,matched⟩ := forth x xd
        have agrees := (old.2.2 _ _ (st.append xd) (tt.append yd)).mp matched
        exact (mem_test hm).mpr ⟨tt,y,yd,fun X hX => (agrees X hX).symm.trans (desc X hX)⟩
      · intro ht
        obtain ⟨_,y,yd,desc⟩ := (mem_test hm).mp ht
        obtain ⟨x,xd,matched⟩ := back y yd
        have agrees := (old.2.2 _ _ (st.append xd) (tt.append yd)).mp matched
        exact (mem_test hm).mpr ⟨st,x,xd,fun X hX => (agrees X hX).trans (desc X hX)⟩
    · intro agrees
      apply (same_succ d hn s t).mpr
      refine ⟨compatible_of_tuples hm st tt,?_,?_⟩
      · intro x xd
        let T := signature B (s ⁀' x)
        have inC : test d m B T ∈ C := member T sep_subset
        have hs : s ∈ test d m B T :=
          (mem_test hm).mpr ⟨st,x,xd,fun X hX => signature_match B _ X hX⟩
        obtain ⟨_,y,yd,desc⟩ := (mem_test hm).mp ((agrees _ inC).mp hs)
        refine ⟨y,yd,(old.2.2 _ _ (st.append xd) (tt.append yd)).mpr ?_⟩
        exact fun X hX => (signature_match B _ X hX).trans (desc X hX).symm
      · intro y yd
        let T := signature B (t ⁀' y)
        have inC : test d m B T ∈ C := member T sep_subset
        have ht : t ∈ test d m B T :=
          (mem_test hm).mpr ⟨tt,y,yd,fun X hX => signature_match B _ X hX⟩
        obtain ⟨_,x,xd,desc⟩ := (mem_test hm).mp ((agrees _ inC).mpr ht)
        refine ⟨x,xd,(old.2.2 _ _ (st.append xd) (tt.append yd)).mpr ?_⟩
        exact fun X hX => (desc X hX).trans (signature_match B _ X hX).symm

theorem basis_exists (d : V) {n m : V} (hn : n ∈ (ω : V)) (hm : m ∈ (ω : V)) :
    ∃ B, Basis d n m B := by
  have every : ∀ n ∈ (ω : V), ∀ m ∈ (ω : V), ∃ B, Basis d n m B := by
    apply naturalNumber_induction (fun n => ∀ m ∈ (ω : V), ∃ B, Basis d n m B) (by definability)
    · exact fun m hm => atom_basis d hm
    · intro n hn ih m hm
      obtain ⟨B,old⟩ := ih (succ m) (ω_succ_closed hm)
      exact successor_basis hn hm old
  exact every n hn m hm

theorem ReadsTuple.imageTuple {d e g s t m : V} (fn : g ∈ e ^ d)
    (tuple : Tuple d s m) (reads : ReadsTuple g s t) : Tuple e t m := by
  refine ⟨reads.sequence, reads.length.trans tuple.2.1, ?_⟩
  intro y inside
  obtain ⟨i, entry⟩ := mem_range_iff.mp inside
  have iIn : i ∈ lh s := reads.length ▸ reads.sequence.lt_lh_of_mem entry
  have same := reads.sequence.znth_eq_of_mem entry
  have mapped := reads.each i iIn
  rw [same] at mapped
  exact (mem_of_mem_functions fn mapped).2

/-- Elementarity for all native words implies every native finite-round
back-and-forth relation, including nonstandard finite depths. -/
theorem same_of_elementary {d g n m s t : V} (nNat : n ∈ (ω : V)) (mNat : m ∈ (ω : V))
    (tuple : Tuple d s m) (read : ReadsTuple g s t) (fn : g ∈ d ^ d)
    (elementary : PreservesSatisfaction d d g) : Same d n s t := by
  have imageTuple : Tuple d t m :=
    ReadsTuple.imageTuple fn tuple read
  obtain ⟨B,basis⟩ := basis_exists d nNat mNat
  apply (basis.2.2 s t tuple imageTuple).mpr
  intro X hX
  obtain ⟨_,word,index,node,meaning⟩ := basis.2.1 X hX
  have preserved := elementary word node.formed index node.indexMem s (node.arityEq.symm ▸ tuple) t read
  exact (meaning s tuple).symm.trans (preserved.trans (meaning t imageTuple))

end OpenTuring.SetTheory.Classes.TypeBasis
