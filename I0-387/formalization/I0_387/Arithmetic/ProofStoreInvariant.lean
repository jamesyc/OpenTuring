module
public import I0_387.Arithmetic.ProofPackets
public import OpenTuring.Arithmetic.SequenceIteration
public import OpenTuring.Calculus.SevenHead.Internal.Connectives

@[expose] public section

open OpenTuring.Search.CounterExpressions
namespace I0_387Native.ProofCommands

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.ArithmeticSequence (Iteration)
open OpenTuring.Internal (cantor cantorLeft cantorRight cantorDecode cantor_zero cantorLeft_pair cantorRight_pair)
open OpenTuring.Calculus.ProofCommands (Command ProofStore)
open OpenTuring.Internal (evalb_definable)
open OpenTuring.Calculus.TaggedExpressions
open OpenTuring.Search.CounterExpressions (modelTag)
open OpenTuring.Calculus.SevenHead.Books (Proves)

variable {C : CalculusConfig}
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private theorem compare_iteration {step : V → V} {x y first second n m offset : V}
    (original : Iteration step x first n) (segment : Iteration step y second m)
    (boundary : znth first offset = y) (bounded : offset + m ≤ n) :
    ∀ i ≤ m, znth first (offset + i) = znth second i := by
  intro i
  induction i using ISigma1.sigma1_succ_induction with
  | zero => intro _; rw [add_zero, boundary, segment.begins]
  | succ i ih =>
    intro bound
    have prior := succ_le_iff_lt.mp bound
    have inside : offset + i < n := (add_lt_add_right prior offset).trans_le bounded
    rw [← add_assoc, original.advances _ inside, segment.advances _ prior, ih (le_of_lt prior)]
  | hP => definability

/-- A packed stack carries a proof on each link in its internally
finite decoding history. The empty tail is the native truth word. -/
def StoredStack (C : CalculusConfig) (stack : V) : Prop :=
  ∃ n history : V, Iteration cantorRight stack history n ∧ znth history n = 0 ∧
    ∀ i < n, C.Prov (cantorLeft (znth history i))

private theorem derivable_defined : 𝚺ᴬ₁-Predicate[V] (C.Prov : V → Prop) :=
  ArithmeticPredicate.prov_defined C.order (C.choiceCode : V) (C.rankCode : V)

theorem derivable_stack_defined : 𝚺ᴬ₁-Predicate[V] (StoredStack C : V → Prop) := by
  have proof := derivable_defined (C := C) (V := V)
  have shape : 𝚺ᴬ₁-Predicate[V] (fun stack : V => ∃ n history : V,
    Seq history ∧ lh history = n + 1 ∧ znth history 0 = stack ∧
    (∀ i < n, znth history (i + 1) = cantorRight (znth history i)) ∧
    znth history n = 0 ∧ ∀ i < n, C.Prov (cantorLeft (znth history i))) := by definability
  exact shape.of_iff fun _ =>
    ⟨fun ⟨n, h, steps, ended, ready⟩ => ⟨n, h, steps.sequence, steps.size, steps.begins, steps.advances, ended, ready⟩,
      fun ⟨n, h, seq, len, first, step, ended, ready⟩ => ⟨n, h, ⟨seq, len, first, step⟩, ended, ready⟩⟩

theorem StoredStack.empty : StoredStack C (0 : V) := by
  have run := Iteration.singleton cantorRight (0 : V)
  exact ⟨0, _, run, run.begins, fun _ h => (not_lt_zero h).elim⟩

theorem StoredStack.push {f tail : V} (head : C.Prov f) (rest : StoredStack C tail) :
    StoredStack C (cantor f tail) := by
  obtain ⟨n, old, original, ended, valid⟩ := rest
  obtain ⟨new, run⟩ := Iteration.exists cantorRight (by definability) (cantor f tail) (1 + n)
  have first : znth new 1 = tail := by
    rw [← zero_add (1 : V), run.advances 0 (by simp), run.begins, cantorRight_pair]
  have agrees := compare_iteration run original first (le_refl (1 + n))
  refine ⟨1 + n, new, run, (agrees n (le_refl _)).trans ended, fun i hi => ?_⟩
  by_cases zero : i = 0
  · subst i
    simpa only [run.begins, cantorLeft_pair] using head
  · obtain ⟨j, eq⟩ := eq_succ_of_pos (pos_iff_ne_zero.mpr zero)
    rw [eq, add_comm j 1] at hi ⊢
    have smaller : j < n := lt_of_add_lt_add_left hi
    rw [agrees j (le_of_lt smaller)]
    exact valid j smaller

theorem StoredStack.pop {stack : V} (known : StoredStack C stack) :
    C.Prov (cantorLeft stack) ∧ StoredStack C (cantorRight stack) := by
  obtain ⟨n, old, original, ended, valid⟩ := known
  by_cases zero : n = 0
  · have empty : stack = 0 := original.begins.symm.trans (zero ▸ ended)
    rw [empty]
    have left : cantorLeft (0 : V) = 0 := by simpa only [cantor_zero] using cantorLeft_pair (0 : V) 0
    have right : cantorRight (0 : V) = 0 := by simpa only [cantor_zero] using cantorRight_pair (0 : V) 0
    exact ⟨left.symm ▸ Proves.single .truth, right.symm ▸ StoredStack.empty⟩
  · have nonzero := pos_iff_ne_zero.mpr zero
    obtain ⟨m, eq⟩ := eq_succ_of_pos nonzero
    have length : 1 + m = n := (add_comm _ _).trans eq.symm
    obtain ⟨new, run⟩ := Iteration.exists cantorRight (by definability) (cantorRight stack) m
    have boundary : znth old 1 = cantorRight stack := by
      rw [← zero_add (1 : V), original.advances 0 nonzero, original.begins]
    have agrees := compare_iteration original run boundary length.le
    refine ⟨original.begins ▸ valid 0 nonzero, m, new, run, ?_, fun j hj => ?_⟩
    · rw [← agrees m (le_refl _), length, ended]
    · rw [← agrees j (le_of_lt hj)]
      exact valid _ (length ▸ add_lt_add_right hj 1)

private theorem StoredStack.fold {forms : List V} {tail : V}
    (proof : ∀ f ∈ forms, C.Prov f) (rest : StoredStack C tail) :
    StoredStack C (forms.foldr cantor tail) := by
  induction forms with
  | nil => exact rest
  | cons f forms ih =>
    exact (ih (fun e he => proof e (List.mem_cons_of_mem _ he))).push (proof f (by simp))

structure Carried (C : CalculusConfig) (s : ProofStore V) : Prop where
  top : C.Prov s.top
  stack : StoredStack C s.stack
  cache : C.Prov s.cache

theorem carried_decode_definable : 𝚺ᴬ₁-Predicate[V] (fun z => Carried C (storeDecode z : ProofStore V)) := by
  have proof := derivable_defined (C := C) (V := V)
  have stack := derivable_stack_defined (C := C) (V := V)
  have equivalent (z : V) : Carried C (storeDecode z : ProofStore V) ↔
      C.Prov (storeDecode z).top ∧ StoredStack C (storeDecode z).stack ∧ C.Prov (storeDecode z).cache :=
    ⟨fun h => ⟨h.top, h.stack, h.cache⟩, fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩
  have decoded : 𝚺ᴬ₁-Predicate[V] (fun z =>
      C.Prov (storeDecode z).top ∧ StoredStack C (storeDecode z).stack ∧ C.Prov (storeDecode z).cache) := by
    unfold storeDecode
    definability
  exact decoded.of_iff equivalent

private theorem axioms_carried (mode y f : V) (s : ProofStore V) (known : Carried C s) :
    Carried C (axioms C mode y f s) := by
  have saved := known.stack.push known.top
  have general := Proves.gen known.cache s.operand
  have base := saved.push general
  refine ⟨?_, base.fold (fun p member => Proves.single (.head _ _ _ _ p member)), Proves.single .truth⟩
  change C.Prov (if mode = s.operand ∨ mode = s.cache + y then 0
    else (axiomEncoding C).bundle s.operand (s.cache + y) mode)
  split
  · exact Proves.single .truth
  · rename_i distinct
    exact Proves.single (.bundle _ _ _ (fun h => distinct (.inl h)) (fun h => distinct (.inr h)))

/-- Every command preserves the internally coded store invariant unless
its cache already contains a derivation of contradiction. -/
theorem safe_command (consistent : ¬ C.Prov (1 : V)) (cmd : Command V) {s : ProofStore V}
    (known : Carried C s) : ∃ t, execute C cmd s = some t ∧ Carried C t := by
  have truth : C.Prov (0 : V) := Proves.single .truth
  cases cmd with
  | mp p =>
    by_cases matchCode : s.cache = modelTag 4 0 s.top (s.operand + p)
    · have result := Proves.mp known.top (matchCode ▸ known.cache)
      exact ⟨⟨s.operand + p, cantor 0 s.stack, s.operand + p, 0⟩, by simp [execute, matchCode],
        result, known.stack.push truth, truth⟩
    · exact ⟨⟨0, s.stack, s.operand + p, 0⟩, by simp [execute, matchCode], truth, known.stack, truth⟩
  | drop p =>
    exact ⟨_, rfl, known.cache, known.stack.push known.top, known.cache⟩
  | nip p =>
    have miss : s.cache ≠ 1 := fun h => consistent (h ▸ known.cache)
    have pop := known.stack.pop
    exact ⟨⟨s.top, (cantorDecode s.stack).2, s.operand + p, (cantorDecode s.stack).1⟩,
      by simp [execute, miss], known.top, pop.2, pop.1⟩
  | extra p =>
    exact ⟨_, rfl, Proves.single .secondAxiom, (known.stack.push known.top).push (Proves.single .firstAxiom), truth⟩
  | ax mode p y f =>
    exact ⟨_, rfl, axioms_carried (C := C) mode y f {s with operand := s.operand + p} ⟨known.top, known.stack, known.cache⟩⟩

end I0_387Native.ProofCommands
