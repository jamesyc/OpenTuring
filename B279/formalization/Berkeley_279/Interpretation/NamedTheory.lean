module
public import OpenTuring.Calculus.CGB2.Named.Compilation
public import Berkeley_279.Interpretation.ExtensionalityProof
@[expose] public section

namespace Berkeley_279.NamedTheory
open OpenTuring.ClassicalProof.Named OpenTuring.ClassicalProof.CGB2Iso
open OpenTuring.Calculus.CGB2.Named

/-- The original native derivability predicate, expressed in the pinned
compiler's code convention by the proved Cantor involution. -/
def Native (n : Nat) : Prop := OpenTuring.Calculus.CGB2.BeforeAX.Derives Source.extraAxioms (sw n)

theorem base {p : Nat} (h : CGB2Proof p) : Native p := .base (sw_of_logic h)

theorem mp {a b : Nat} (ha : Native a) (h : Native (cI a b)) : Native b := by
  unfold Native at *
  rw [sw_cI] at h
  exact .mp h ha

theorem gen (x : Nat) {a : Nat} (h : Native a) : Native (cQ x a) := by
  unfold Native at *
  rw [sw_cQ]
  exact .gen (sw x) h

/-- Exact literal syntax is converted to the compiler representation using
the reusable wrapper equivalence, after native `E` has been eliminated. -/
theorem native_of_raw (p : Source.Formula) (pure : p.Pure) (separated : Separated p)
    (h : OpenTuring.Calculus.CGB2.BeforeAX.Derives Source.extraAxioms p.code) : Native (toCGB2 (named p)) := by
  have implication := base (raw_compilation p pure separated).1
  unfold Native at implication ⊢
  rw [sw_cI, sw_invol] at implication
  exact .mp implication h

/-- Close exactly the source labels. Repeated bound labels are harmless;
the source's open matrices are the assumptions, and native GEN closes them. -/
def close (p : Source.Formula) : Source.Formula :=
  (List.range 9).foldr Source.Formula.Q p

theorem close_derives (p : Source.Formula) (h : OpenTuring.Calculus.CGB2.BeforeAX.Derives Source.extraAxioms p.code) :
    OpenTuring.Calculus.CGB2.BeforeAX.Derives Source.extraAxioms (close p).code := by
  unfold close
  generalize List.range 9 = xs
  induction xs with
  | nil => exact h
  | cons x xs ih => exact .gen x ih

theorem close_pure (p : Source.Formula) (h : p.Pure) : (close p).Pure := by
  unfold close
  generalize List.range 9 = xs
  induction xs with
  | nil => exact h
  | cons x xs ih => exact ih

theorem close_separated (p : Source.Formula) (h : Separated p) : Separated (close p) := by
  unfold close
  generalize List.range 9 = xs
  induction xs with
  | nil => exact h
  | cons x xs ih => exact ih

/-- The three pure literal matrices and the pure-membership consequence of
the first matrix. Their order records the original four emitted axioms. -/
def matrices : List Source.Formula :=
  [Interpretation.pureExtensionality, Source.axiom2, Source.axiom3, Source.axiom4]

theorem matrices_derive (p : Source.Formula) (h : p ∈ matrices) :
    OpenTuring.Calculus.CGB2.BeforeAX.Derives Source.extraAxioms p.code := by
  simp only [matrices, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact Interpretation.derives_pure_extensionality
  · exact .axiom (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact .axiom (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact .axiom List.mem_cons_self

theorem matrices_pure (p : Source.Formula) (h : p ∈ matrices) : p.Pure ∧ Separated p := by
  simp only [matrices, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [Interpretation.pureExtensionality, Interpretation.incomingAgreement,
      Source.axiom2, Source.axiom3, Source.axiom4, OpenTuring.Calculus.CGB2.Primitive.Formula.Pure, Separated]

/-- An explicit ordinary named-variable theory: the library's full hull
schema, equality characterized by both membership positions, and the
universal closures of the four exact matrices. -/
def Axiom (p : FOFormula) : Prop :=
  CGB2Ax p ∨ (∃ x y, p = equalityDefinition x y) ∨ ∃ q ∈ matrices, p = named (close q)

theorem axiom_native (p : FOFormula) (h : Axiom p) : Native (toCGB2 p) := by
  rcases h with h | ⟨x, y, rfl⟩ | ⟨q, hq, rfl⟩
  · exact base (cgb2Ax_sound p h)
  · exact base (equalityDefinition_proof x y)
  · obtain ⟨pure, separated⟩ := matrices_pure q hq
    exact native_of_raw _ (close_pure q pure) (close_separated q separated)
      (close_derives q (matrices_derive q hq))

/-- Every proof in this explicitly stated named theory compiles into the
actual native extension; this theorem is a proof translation, not a
definition of consistency or a completeness hypothesis. -/
theorem compile {p : FOFormula} (proof : ND Axiom [] p) : Native (toCGB2 p) :=
  (compile_nd base mp gen axiom_native proof).empty

/-- Native consistency therefore rules out an ordinary natural-deduction
contradiction from the emitted matrices and the full library hull schema. -/
theorem consistent_of_native_consistent (consistent : OpenTuring.Calculus.CGB2.BeforeAX.Consistent Source.extraAxioms) :
    ¬ND Axiom [] .bot := by
  intro contradiction
  have falseProof : OpenTuring.Calculus.CGB2.BeforeAX.Derives Source.extraAxioms OpenTuring.Calculus.CGB2.cF := by
    simpa only [Native, toCGB2, sw_two] using compile contradiction
  exact consistent (.mp (.base (OpenTuring.Calculus.CGB2.proof_explosion 1)) falseProof)

end Berkeley_279.NamedTheory
