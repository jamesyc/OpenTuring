module
public import OpenTuring.SetTheory.Classes.RelativeConstructibleSemantics
public import OpenTuring.SetTheory.Graphs.FunctionFamilies

/-! Equivalent numerical descriptions of internally definable subsets. -/
@[expose] public section

open OpenTuring.SetTheory.Coding.FormulaWords OpenTuring.OmegaInterpretation
namespace OpenTuring.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private noncomputable def zeroWhen (test : V → Prop) (f : V → V) (i : V) : V := by
  classical
  exact if test i then 0 else f i

private theorem zeroWhen_definable (test : V → Prop) (testDef : ℒₛₑₜ-predicate[V] test)
    (f : V → V) (fDef : ℒₛₑₜ-function₁[V] f) : ℒₛₑₜ-function₁[V] (zeroWhen test f) := by
  let G (y i : V) := (test i ∧ y = 0) ∨ (¬test i ∧ y = f i)
  have defined : ℒₛₑₜ-relation[V] G := by unfold G; definability
  exact defined.of_iff fun v => by
    by_cases h : test (v 1) <;> simp [zeroWhen, G, h]

private noncomputable def cleanedRecord (w i : V) : V :=
  let kind := nodeKind w
  nodeRecord (nodeArity w i) (kind i)
    (zeroWhen (fun i => kind i = SetTheory.ofNat 2) (firstOperand w) i)
    (zeroWhen (fun i => kind i = SetTheory.ofNat 2 ∨ kind i = SetTheory.ofNat 4) (secondOperand w) i)

private theorem cleanedRecord_definable (w : V) : ℒₛₑₜ-function₁[V] (cleanedRecord w) := by
  have arity := nodeArity_defined (V := V)
  have kind := nodeKind_defined (V := V)
  have left := firstOperand_defined (V := V)
  have right := secondOperand_defined (V := V)
  have cleanLeft := zeroWhen_definable (fun i => nodeKind w i = SetTheory.ofNat 2) (by definability) (firstOperand w) (by definability)
  have cleanRight := zeroWhen_definable (fun i => nodeKind w i = SetTheory.ofNat 2 ∨ nodeKind w i = SetTheory.ofNat 4) (by definability)
    (secondOperand w) (by definability)
  unfold cleanedRecord nodeRecord
  definability

def NumericWord (w : V) : Prop :=
  ∀ i ∈ lh w, ∃ n ∈ (ω : V), ∃ tag ∈ (ω : V), ∃ x ∈ (ω : V), ∃ y ∈ (ω : V),
    znth w i = nodeRecord n tag x y

/-- Finite sequences of four natural-number fields suffice for formula
descriptors of arbitrary definable subsets. -/
noncomputable def formulaRecordTuples (V : Type) [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] : V :=
  tupleUniverse ((ω : V) ×ˢ ((ω : V) ×ˢ ((ω : V) ×ˢ (ω : V))))

/-- Normalization only needs a bound for the four natural fields. The
caller can choose a tuple space or a rank level as the record carrier. -/
theorem normalize_formula_word_in (W : V)
    (bound : ∀ a ∈ (ω : V), ∀ b ∈ (ω : V), ∀ x ∈ (ω : V), ∀ y ∈ (ω : V), nodeRecord a b x y ∈ W)
    {w : V} (formed : IsFormulaWord w) :
    ∃ u ∈ W ^ lh w, IsFormulaWord u ∧ lh u = lh w ∧
      (∀ i ∈ lh w, nodeArity u i = nodeArity w i) ∧
      NumericWord u ∧ ∀ d i args, Satisfies d u i args ↔ Satisfies d w i args := by
  let F := cleanedRecord w
  have defined : ℒₛₑₜ-function₁[V] F := cleanedRecord_definable w
  let u := functionGraphOver (lh w) F defined
  have naturalFields (i : V) (inside : i ∈ lh w) :
      nodeArity w i ∈ (ω : V) ∧ nodeKind w i ∈ (ω : V) ∧
      zeroWhen (fun i => nodeKind w i = SetTheory.ofNat 2) (firstOperand w) i ∈ (ω : V) ∧
      zeroWhen (fun i => nodeKind w i = SetTheory.ofNat 2 ∨ nodeKind w i = SetTheory.ofNat 4) (secondOperand w) i ∈ (ω : V) := by
    have words := (formed.2.2 i inside).1
    have iNat : i ∈ (ω : V) := (show IsOrdinal (ω : V) from inferInstance).toIsTransitive.transitive _ formed.2.1 i inside
    have belowNat {x y : V} (xy : x ∈ y) (yNat : y ∈ (ω : V)) : x ∈ (ω : V) :=
      (show IsOrdinal (ω : V) from inferInstance).toIsTransitive.transitive y yNat x xy
    have tagNatural (k : Nat) (tag : nodeKind w i = SetTheory.ofNat k) : nodeKind w i ∈ (ω : V) :=
      tag.symm ▸ (show (SetTheory.ofNat k : V) ∈ (ω : V) from ofNat_mem_ω k)
    refine ⟨words, ?_⟩
    rcases (formed.2.2 i inside).2 with ⟨tag, x, y⟩ | ⟨tag, x, y⟩ | tag |
      ⟨tag, x, y, _, _⟩ | ⟨tag, x, _⟩ | ⟨tag, x, y, _⟩
    · change nodeKind w i = SetTheory.ofNat 0 at tag
      refine ⟨tagNatural 0 tag, ?_⟩
      simpa [zeroWhen, tag, (ofNat_injective (V := V)).eq_iff] using And.intro (belowNat x words) (belowNat y words)
    · change nodeKind w i = SetTheory.ofNat 1 at tag
      refine ⟨tagNatural 1 tag, ?_⟩
      simpa [zeroWhen, tag, (ofNat_injective (V := V)).eq_iff] using And.intro (belowNat x words) (belowNat y words)
    · change nodeKind w i = SetTheory.ofNat 2 at tag
      refine ⟨tagNatural 2 tag, ?_⟩
      simp [zeroWhen, tag]
    · change nodeKind w i = SetTheory.ofNat 3 at tag
      refine ⟨tagNatural 3 tag, ?_⟩
      simpa [zeroWhen, tag, (ofNat_injective (V := V)).eq_iff] using And.intro (belowNat x iNat) (belowNat y iNat)
    · change nodeKind w i = SetTheory.ofNat 4 at tag
      refine ⟨tagNatural 4 tag, ?_⟩
      simpa [zeroWhen, tag, (ofNat_injective (V := V)).eq_iff] using belowNat x iNat
    · change nodeKind w i = SetTheory.ofNat 5 at tag
      refine ⟨tagNatural 5 tag, ?_⟩
      simpa [zeroWhen, tag, (ofNat_injective (V := V)).eq_iff] using And.intro (belowNat x iNat) (belowNat y words)
  have classBounds (i : V) (inside : i ∈ lh w) : F i ∈ W := by
    obtain ⟨arity, kind, x, y⟩ := naturalFields i inside
    exact bound _ arity _ kind _ x _ y
  have function : u ∈ W ^ lh w := functionGraphOver_function _ W F defined classBounds
  have seq : Seq u := ⟨IsFunction.of_mem function, lh w, domain_eq_of_mem_function function, isOrdinal_lh w⟩
  have length : lh u = lh w := seq.lh_eq_of (domain_eq_of_mem_function function)
  have fields (i : V) (inside : i ∈ lh w) := nodeRecord_fields
    (seq.znth_eq_of_mem ((functionGraphOver_apply (lh w) F defined i (F i)).mpr ⟨inside, rfl⟩))
  have arity (i : V) (inside : i ∈ lh w) : nodeArity u i = nodeArity w i := (fields i inside).1
  have known (i : V) (hi : i ∈ lh w) {j : V} (hj : j ∈ i) : nodeArity u j = nodeArity w j :=
    arity j ((isOrdinal_lh w).toIsTransitive.transitive i hi j hj)
  have well : IsFormulaWord u := by
    refine ⟨seq, length.symm ▸ formed.2.1, fun i hi => ?_⟩
    have iIn : i ∈ lh w := length ▸ hi
    obtain ⟨a, kind, x, y⟩ := fields i iIn
    unfold IsFormulaNode
    rw [a, kind, x, y]
    refine ⟨(formed.2.2 i iIn).1, ?_⟩
    rcases (formed.2.2 i iIn).2 with ⟨tag, xIn, yIn⟩ | ⟨tag, xIn, yIn⟩ | tag |
      ⟨tag, xIn, yIn, xa, ya⟩ | ⟨tag, xIn, xa⟩ | ⟨tag, xIn, yIn, xa⟩
    · left
      change nodeKind w i = SetTheory.ofNat 0 at tag
      exact ⟨tag, by simpa [zeroWhen, tag, (ofNat_injective (V := V)).eq_iff] using And.intro xIn yIn⟩
    · right; left
      change nodeKind w i = SetTheory.ofNat 1 at tag
      exact ⟨tag, by simpa [zeroWhen, tag, (ofNat_injective (V := V)).eq_iff] using And.intro xIn yIn⟩
    · exact Or.inr (.inr (.inl tag))
    · right; right; right; left
      change nodeKind w i = SetTheory.ofNat 3 at tag
      refine ⟨tag, ?_⟩
      simpa [zeroWhen, tag, (ofNat_injective (V := V)).eq_iff] using
        And.intro xIn (And.intro yIn (And.intro ((known i iIn xIn).trans xa) ((known i iIn yIn).trans ya)))
    · right; right; right; right; left
      change nodeKind w i = SetTheory.ofNat 4 at tag
      refine ⟨tag, ?_⟩
      simpa [zeroWhen, tag, (ofNat_injective (V := V)).eq_iff] using And.intro xIn ((known i iIn xIn).trans xa)
    · right; right; right; right; right
      change nodeKind w i = SetTheory.ofNat 5 at tag
      refine ⟨tag, ?_⟩
      simpa [zeroWhen, tag, (ofNat_injective (V := V)).eq_iff] using
        And.intro xIn (And.intro yIn ((known i iIn xIn).trans xa))
  have sameNode (d i table args : V) (inside : i ∈ lh w) :
      NodeSatisfies d u i table args ↔ NodeSatisfies d w i table args := by
    obtain ⟨_, kind, x, y⟩ := fields i inside
    unfold NodeSatisfies
    rw [kind, x, y]
    by_cases bottom : nodeKind w i = SetTheory.ofNat 2
    · simp [zeroWhen, bottom, (ofNat_injective (V := V)).eq_iff]
    by_cases existsTag : nodeKind w i = SetTheory.ofNat 4
    · simp [zeroWhen, existsTag, (ofNat_injective (V := V)).eq_iff]
    simp [zeroWhen, bottom, existsTag]
  refine ⟨u, function, well, length, arity, ?_, fun d i args => ?_⟩
  · intro i hi
    have atW : i ∈ lh w := length ▸ hi
    obtain ⟨arityNat, kindNat, firstNat, secondNat⟩ := naturalFields i atW
    exact ⟨_, arityNat, _, kindNat, _, firstNat, _, secondNat,
      seq.znth_eq_of_mem ((functionGraphOver_apply (lh w) F defined i (F i)).mpr ⟨atW, rfl⟩)⟩
  · obtain ⟨table, interpretation⟩ := evaluation_exists d formed
    have interpreted : EvaluationPrefix d u (lh u) table := by
      refine ⟨interpretation.sequence, interpretation.length.trans length.symm, fun j hj query => ?_⟩
      have inW := length ▸ hj
      rw [arity j inW, sameNode d j table query inW]
      exact interpretation.evaluates j inW query
    exact (Satisfies.iff_mem well interpreted).trans (Satisfies.iff_mem formed interpretation).symm

/-- Clear unused operands, so each record consists of four natural numbers.
The same word then defines the same subset in every ground domain. -/
theorem normalize_formula_word {w : V} (formed : IsFormulaWord w) :
    ∃ u ∈ formulaRecordTuples V, IsFormulaWord u ∧ lh u = lh w ∧
      (∀ i ∈ lh w, nodeArity u i = nodeArity w i) ∧
      NumericWord u ∧ ∀ d i args, Satisfies d u i args ↔ Satisfies d w i args := by
  let N := (ω : V)
  obtain ⟨u, fn, well, same⟩ := normalize_formula_word_in (N ×ˢ (N ×ˢ (N ×ˢ N)))
    (fun _ arity _ kind _ x _ y => mem_prod_iff.mpr ⟨_,arity,_,mem_prod_iff.mpr ⟨_,kind,_,mem_prod_iff.mpr ⟨_,x,_,y,rfl⟩,rfl⟩,rfl⟩) formed
  exact ⟨u, (mem_tupleUniverse _ _).mpr ⟨well.1, well.2.1, range_subset_of_mem_function fn⟩,
    well, same⟩

theorem descriptors_of_record_tuples {C S y : V} (contains : formulaRecordTuples V ⊆ C)
    (hy : y ∈ definableSubsets S) :
    ∃ w ∈ C, IsFormulaWord w ∧ ∃ i ∈ lh w, ∃ args ∈ tupleUniverse S,
      nodeArity w i = SetTheory.succ (lh args) ∧ ∀ a ∈ S, a ∈ y ↔ Satisfies S w i (args ⁀' a) := by
  obtain ⟨w,wf,i,hi,args,tuple,arity,truth⟩ := ((mem_definableSubsets _ _).mp hy).2
  obtain ⟨u, inside, uf, len, arities, _, agree⟩ := normalize_formula_word wf
  exact ⟨u,contains u inside,uf,i,len.symm ▸ hi,args,tuple,(arities i hi).trans arity,
    fun a ha => (truth a ha).trans (agree S i (args ⁀' a)).symm⟩

end OpenTuring.SetTheory.Classes
