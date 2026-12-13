module
public import OpenTuring.SetTheory.Coding.FormulaWordConstructors
public import OpenTuring.SetTheory.Coding.FormulaWordAppend
public import OpenTuring.SetTheory.FiniteSets

@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords

/-! Boolean and existential operations on truth sets represented by
internally finite words. Finite conjunction uses native finite-set
induction, including in nonstandard models. -/
namespace OpenTuring.SetTheory.Classes.RepresentedSets
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Classes
open OpenTuring.SetTheory.FiniteSets
open OpenTuring.OmegaInterpretation (add)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def tuples (d n : V) : V := sep (tupleUniverse d) (fun s => lh s = n) (by definability)

theorem mem_tuples_raw (d n s : V) : s ∈ tuples d n ↔ s ∈ tupleUniverse d ∧ lh s = n := by
  rw [tuples,mem_sep_iff]

theorem mem_tuples {d n s : V} (hn : n ∈ (ω : V)) : s ∈ tuples d n ↔ Tuple d s n := by
  rw [mem_tuples_raw,mem_tupleUniverse]
  exact ⟨fun h => ⟨h.1.1,h.2,h.1.2.2⟩,fun h => ⟨⟨h.1,h.2.1.symm ▸ hn,h.2.2⟩,h.2.1⟩⟩

instance tuples_defined : ℒₛₑₜ-function₂[V] tuples := by
  have graph : ℒₛₑₜ-relation₃ (fun z d n : V => ∀ s, s ∈ z ↔ Seq s ∧ lh s ∈ (ω : V) ∧ range s ⊆ d ∧ lh s = n) := by definability
  exact graph.of_iff fun v => by
    change v 0 = tuples (v 1) (v 2) ↔ _
    rw [mem_ext_iff]
    simp only [mem_tuples_raw,mem_tupleUniverse,and_assoc]

instance node_defined : ℒₛₑₜ-relation₃[V] FormulaNodeAt := by
  letI := formulaWord_defines (V := V) |>.to_definable
  letI := nodeArity_defined (V := V)
  have graph : ℒₛₑₜ-relation₃ (fun word index n : V => IsFormulaWord word ∧ index ∈ lh word ∧ nodeArity word index = n) := by definability
  exact graph.of_iff fun v => ⟨fun h => ⟨h.formed,h.indexMem,h.arityEq⟩,fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩

def Represented (d n X : V) : Prop :=
  X ⊆ tuples d n ∧ ∃ word index, FormulaNodeAt word index n ∧
    ∀ args, Tuple d args n → (Satisfies d word index args ↔ args ∈ X)

instance represented_defined : ℒₛₑₜ-relation₃[V] Represented := by
  letI := tuple_defines (V := V) |>.to_definable
  letI := satisfies_defines (V := V) |>.to_definable
  unfold Represented
  definability

theorem empty_word : IsFormulaWord (0 : V) := by
  refine ⟨seq_empty,?_,?_⟩
  · simpa only [zero_def,lh_empty] using (zero_mem_ω (V := V))
  · intro i hi
    simpa only [zero_def,lh_empty,not_mem_empty] using hi

theorem Represented.universe (d : V) {n : V} (hn : n ∈ (ω : V)) : Represented d n (tuples d n) := by
  obtain ⟨bottom,_⟩ := append_bot (empty_word (V := V)) hn
  obtain ⟨top,truth⟩ := FormulaNodeAt.append_imp bottom bottom
  refine ⟨subset_refl _,_,_,top,?_⟩
  intro s tuple
  exact (truth tuple).trans ⟨fun _ => (mem_tuples hn).mpr tuple,fun _ h => h⟩

noncomputable def atom (d n i j : V) : V :=
  sep (tuples d n) (fun s => znth s i ∈ znth s j) (by definability)

instance atom_defined (d n : V) : ℒₛₑₜ-function₂ (atom d n) := by
  have rel : ℒₛₑₜ-relation₃ (fun X i j : V => ∀ s, s ∈ X ↔ s ∈ tuples d n ∧ znth s i ∈ znth s j) := by definability
  exact rel.of_iff fun v => by
    change v 0 = atom d n (v 1) (v 2) ↔ _
    rw [mem_ext_iff]
    simp only [atom,mem_sep_iff]

theorem Represented.atom {d n i j : V} (hn : n ∈ (ω : V)) (hi : i ∈ n) (hj : j ∈ n) :
    Represented d n (atom d n i j) := by
  obtain ⟨node,truth⟩ := FormulaNodeAt.append_mem (empty_word (V := V)) hn hi hj
  refine ⟨sep_subset,_,_,node,?_⟩
  intro s tuple
  rw [RepresentedSets.atom,mem_sep_iff]
  exact (truth tuple).trans ⟨fun h => ⟨(mem_tuples hn).mpr tuple,h⟩,And.right⟩

noncomputable def complement (d n X : V) : V := sep (tuples d n) (fun s => s ∉ X) (by definability)

theorem Represented.complement {d n X : V} (rep : Represented d n X) :
    Represented d n (complement d n X) := by
  obtain ⟨bound,word,i,node,meaning⟩ := rep
  have hn : n ∈ (ω : V) := node.arityEq ▸ (node.formed.2.2 i node.indexMem).1
  obtain ⟨bottom,bottomTruth⟩ := append_bot node.formed hn
  let front := FormulaPrefix.append word (nodeRecord n 2 0 0) node.formed.1
  obtain ⟨out,outTruth⟩ := FormulaNodeAt.append_imp (node_transfer front bottom.formed node) bottom
  refine ⟨sep_subset,_,_,out,?_⟩
  intro s tuple
  have eq := (outTruth tuple).trans (((front.satisfaction node.formed bottom.formed node.indexMem).symm.trans (meaning s tuple)).imp
    (iff_false_intro (bottomTruth tuple)))
  rw [RepresentedSets.complement,mem_sep_iff]
  exact eq.trans ⟨fun h => ⟨(mem_tuples hn).mpr tuple,h⟩,And.right⟩

theorem Represented.inter {d n X Y : V} (left : Represented d n X) (right : Represented d n Y) :
    Represented d n (X ∩ Y) := by
  obtain ⟨xb,wx,ix,nx,mx⟩ := left
  obtain ⟨yb,wy,iy,ny,my⟩ := right
  obtain ⟨whole,compiled⟩ := WordAppend.exists_append nx.formed ny.formed
  have wholeWf := compiled.formed nx.formed ny.formed
  have xn := node_transfer compiled.front wholeWf nx
  have yn : FormulaNodeAt whole (add (lh wx) iy) n :=
    ⟨wholeWf,compiled.inside nx.formed ny.formed ny.indexMem,(compiled.fields ny.indexMem).1.trans ny.arityEq⟩
  obtain ⟨both,bi,_,node,truth⟩ := conjunction xn yn
  refine ⟨fun s hs => xb s (mem_inter_iff.mp hs).1,both,bi,node,?_⟩
  intro s tuple
  rw [mem_inter_iff]
  exact (truth d s tuple).trans
    (((compiled.front.satisfaction nx.formed wholeWf nx.indexMem).symm.trans (mx s tuple)).and
      ((compiled.satisfaction nx.formed ny.formed ny.indexMem (ny.arityEq.symm ▸ tuple)).symm.trans (my s tuple)))

noncomputable def project (d n X : V) : V :=
  sep (tuples d n) (fun s => ∃ x ∈ d, (s ⁀' x) ∈ X) (by definability)

instance project_defined (d n : V) : ℒₛₑₜ-function₁ (project d n) := by
  have rel : ℒₛₑₜ-relation (fun Y X : V => ∀ s, s ∈ Y ↔ s ∈ tuples d n ∧ ∃ x ∈ d, (s ⁀' x) ∈ X) := by definability
  exact rel.of_iff fun v => by
    change v 0 = project d n (v 1) ↔ _
    rw [mem_ext_iff]
    simp only [project,mem_sep_iff]

theorem Represented.project {d n X : V} (hn : n ∈ (ω : V)) (rep : Represented d (succ n) X) :
    Represented d n (project d n X) := by
  obtain ⟨bound,word,i,node,meaning⟩ := rep
  obtain ⟨out,truth⟩ := FormulaNodeAt.append_ex hn node
  refine ⟨sep_subset,_,_,out,?_⟩
  intro s tuple
  rw [RepresentedSets.project,mem_sep_iff]
  exact ((truth tuple).trans (exists_congr fun x => and_congr_right fun xd => meaning _ (tuple.append xd))).trans
    ⟨fun h => ⟨(mem_tuples hn).mpr tuple,h⟩,And.right⟩

noncomputable def characteristic (d n B T : V) : V :=
  sep (tuples d n) (fun s => ∀ X ∈ B, s ∈ X ↔ X ∈ T) (by definability)

instance characteristic_defined (d n : V) : ℒₛₑₜ-function₂ (characteristic d n) := by
  have rel : ℒₛₑₜ-relation₃ (fun C B T : V => ∀ s, s ∈ C ↔ s ∈ tuples d n ∧ ∀ X ∈ B, s ∈ X ↔ X ∈ T) := by definability
  exact rel.of_iff fun v => by
    change v 0 = characteristic d n (v 1) (v 2) ↔ _
    rw [mem_ext_iff]
    simp only [characteristic,mem_sep_iff]

theorem represented_characteristic {d n B : V} (hn : n ∈ (ω : V)) (finite : FiniteSet B)
    (all : ∀ X ∈ B, Represented d n X) (T : V) : Represented d n (characteristic d n B T) := by
  apply OpenTuring.SetTheory.FiniteSets.induction finite (fun S => Represented d n (characteristic d n S T)) (by definability)
  · have shape : characteristic d n 0 T = tuples d n := by
      apply mem_ext_iff.mpr
      intro s
      simp [characteristic,zero_def]
    rw [shape]
    exact Represented.universe d hn
  · intro S sub previous X XB
    classical
    by_cases selected : X ∈ T
    · have shape : characteristic d n (insert X S) T = characteristic d n S T ∩ X := by
        apply mem_ext_iff.mpr
        intro s
        simp only [characteristic,mem_sep_iff,mem_inter_iff,mem_insert]
        constructor
        · rintro ⟨st,h⟩
          exact ⟨⟨st,fun Y YS => h Y (.inr YS)⟩,(h X (.inl rfl)).mpr selected⟩
        · rintro ⟨⟨st,h⟩,sx⟩
          exact ⟨st,fun Y hy => by rcases hy with rfl|old; exact ⟨fun _ => selected,fun _ => sx⟩; exact h Y old⟩
      rw [shape]
      exact previous.inter (all X XB)
    · have shape : characteristic d n (insert X S) T = characteristic d n S T ∩ complement d n X := by
        apply mem_ext_iff.mpr
        intro s
        simp only [characteristic,complement,mem_sep_iff,mem_inter_iff,mem_insert]
        constructor
        · rintro ⟨st,h⟩
          exact ⟨⟨st,fun Y YS => h Y (.inr YS)⟩,st,fun sx => selected ((h X (.inl rfl)).mp sx)⟩
        · rintro ⟨⟨st,h⟩,_,sx⟩
          exact ⟨st,fun Y hy => by rcases hy with rfl|old; exact ⟨fun yes => (sx yes).elim,fun yes => (selected yes).elim⟩; exact h Y old⟩
      rw [shape]
      exact previous.inter (all X XB).complement

end OpenTuring.SetTheory.Classes.RepresentedSets
