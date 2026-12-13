module
public import I0_387.Source.CalculusConfig
public import OpenTuring.Calculus.ProofCommands

@[expose] public section

/-! Generic command-word proofs adapted from I0469.ArithmeticProofWords.
Both literal AX orders and both closed EXTRA words are parameters. -/
open OpenTuring.Search.CounterExpressions
namespace I0_387Native.ProofCommands

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Calculus.ProofCommands (Command ProofStore executeCommands executeCommands_append)
open OpenTuring.Internal (cantor cantorDecode cantor_decode_iff cantor_zero)
open OpenTuring.Calculus.TaggedExpressions
open OpenTuring.Calculus.TaggedExpressions (modelCodes)
open OpenTuring.Search.CounterExpressions (modelTag)
open I0_387.Source
open OpenTuring.Calculus.SevenHead.Books

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]

noncomputable def axiomEncoding (C : CalculusConfig) : Presentation V :=
  CodedAX.presentation ArithmeticCalculus.constructors C.order (C.choiceCode : V) (C.rankCode : V)

private theorem heads_length (C : CalculusConfig) (a b c x : V) :
    ((axiomEncoding C).heads a b c x).length = 8 := by
  unfold axiomEncoding CodedAX.presentation axHeads
  cases C.order <;> rfl

noncomputable def axioms (C : CalculusConfig) (mode y formula : V) (s : ProofStore V) : ProofStore V :=
  let a := s.operand
  let b := s.cache + y
  ⟨if mode = a ∨ mode = b then 0 else (axiomEncoding C).bundle a b mode,
    ((axiomEncoding C).heads a b mode formula).foldr cantor
      (cantor (modelTag 4 2 a s.cache) (cantor s.top s.stack)), 0, 0⟩

/-- The parametric native command algebra in a PA model. Formula tags and
the two EXTRA values come from the same definitions as the proof books. -/
noncomputable def execute (C : CalculusConfig) : Command V → ProofStore V → Option (ProofStore V)
  | .mp p, s =>
    let arg := s.operand + p
    if s.cache = modelTag 4 0 s.top arg then some ⟨arg, cantor 0 s.stack, arg, 0⟩
    else some ⟨0, s.stack, arg, 0⟩
  | .drop p, s => some ⟨s.cache, cantor s.top s.stack, s.operand + p, s.cache⟩
  | .nip p, s => if s.cache = 1 then none
    else some ⟨s.top, (cantorDecode s.stack).2, s.operand + p, (cantorDecode s.stack).1⟩
  | .extra _, s => some ⟨(C.rankCode : V), cantor (C.choiceCode : V) (cantor s.top s.stack), 0, 0⟩
  | .ax c p y f, s => some (axioms C c y f {s with operand := s.operand + p})

def Effect (C : CalculusConfig) (word : List (Command V)) (start finish : ProofStore V) : Prop :=
  let result := executeCommands (execute C) word start
  result = none ∨ result = some finish

variable {C : CalculusConfig}

namespace Effect

theorem append {a b : List (Command V)} {s t u : ProofStore V} (first : Effect C a s t) (last : Effect C b t u) :
    Effect C (a ++ b) s u := by
  unfold Effect at first last ⊢
  dsimp only at first last ⊢
  rw [executeCommands_append]
  rcases first with h | h
  · exact Or.inl (by simp only [h, Option.bind_none])
  · rw [h]
    exact last

theorem single {c : Command V} {first last : ProofStore V} (h : execute C c first = some last) : Effect C [c] first last :=
  Or.inr (by simp [executeCommands, h])

end Effect

def neutral (stack : V) : ProofStore V := ⟨0, stack, 0, 0⟩

def nips (count : Nat) : List (Command V) := List.replicate count (.nip 0)

theorem pop_head (top head tail operand cache : V) :
    Effect C [.nip 0] ⟨top, cantor head tail, operand, cache⟩ ⟨top, tail, operand, head⟩ := by
  by_cases hit : cache = 1
  · exact Or.inl (by simp [executeCommands, execute, hit])
  · have unpack := (cantor_decode_iff (cantor head tail) head tail).mpr rfl
    exact Effect.single (by simp [execute, hit, unpack])

theorem pop_to (leading : List V) (top last tail operand cache : V) :
    Effect C (nips (leading.length + 1)) ⟨top, (leading ++ [last]).foldr cantor tail, operand, cache⟩
      ⟨top, tail, operand, last⟩ := by
  induction leading generalizing cache with
  | nil => exact pop_head (C := C) top last tail operand cache
  | cons h hs ih =>
    simpa [nips, List.replicate_succ, Nat.add_assoc] using
      (pop_head (C := C) top h ((hs ++ [last]).foldr cantor tail) operand cache).append (ih h)

def saveTop (operand : V) : List (Command V) := [.ax operand 0 0 0] ++ nips 9 ++ [.mp 0]

theorem save_top (top stack operand cache : V) :
    Effect C (saveTop operand) ⟨top, stack, operand, cache⟩ (neutral (cantor top stack)) := by
  let heads := (axiomEncoding C).heads operand cache operand 0
  let general := modelTag 4 2 operand cache
  let saved := cantor top stack
  have save : Effect C [.ax operand 0 0 0] ⟨top, stack, operand, cache⟩
      ⟨0, (heads ++ [general]).foldr cantor saved, 0, 0⟩ := by
    apply Effect.single
    simp [execute, axioms, heads, general, saved, List.foldr_append]
  have pop := pop_to (C := C) heads 0 general saved 0 0
  have length : heads.length + 1 = 9 := by dsimp [heads]; rw [heads_length]
  rw [length] at pop
  have miss : general ≠ modelTag 4 0 (0 : V) 0 := by simp [general, modelTag]
  have reset : Effect C [.mp 0] ⟨0, saved, 0, general⟩ (neutral saved) :=
    Effect.single (by simp [execute, miss, neutral])
  exact save.append (pop.append reset)

theorem extra (tail : V) : Effect C [.extra 0] (neutral tail)
    ⟨(C.rankCode : V), cantor (C.choiceCode : V) (cantor 0 tail), 0, 0⟩ :=
  Effect.single rfl

/-- Clear an AX or EXTRA frame while retaining its top formula. -/
theorem keep_top (others : List V) (top tail cache : V) :
    Effect C (nips (others.length + 1) ++ saveTop 0)
      ⟨top, (others ++ [0]).foldr cantor tail, 0, cache⟩ (neutral (cantor top tail)) :=
  (pop_to (C := C) others top 0 tail 0 cache).append (save_top (C := C) top tail 0 0)

def selectWord (before after : Nat) : List (Command V) :=
  nips (before + 1) ++ [.drop 0] ++ nips (after + 2) ++ saveTop 0

theorem select_formula (before after : List V) (selected top tail cache : V) :
    Effect C (selectWord before.length after.length)
      ⟨top, (before ++ selected :: after ++ [0]).foldr cantor tail, 0, cache⟩
      (neutral (cantor selected tail)) := by
  let remaining := (after ++ [0]).foldr cantor tail
  have first := pop_to (C := C) before top selected remaining 0 cache
  have stack : (before ++ [selected]).foldr cantor remaining =
      (before ++ selected :: after ++ [0]).foldr cantor tail := by simp [remaining, List.foldr_append]
  rw [stack] at first
  have choose : Effect C [.drop 0] ⟨top, remaining, 0, selected⟩
      ⟨selected, cantor top remaining, 0, selected⟩ := Effect.single (by simp [execute])
  have discard := keep_top (C := C) (top :: after) selected tail selected
  simpa only [selectWord, List.length_cons, Nat.succ_eq_add_one, Nat.add_assoc, List.cons_append,
    List.foldr_cons, remaining, List.append_assoc] using first.append (choose.append discard)

theorem save_rank (tail : V) : Effect C ([.extra 0] ++ nips 2 ++ saveTop 0) (neutral tail)
    (neutral (cantor (C.rankCode : V) tail)) := by
  simpa only [List.append_assoc, List.length_cons, List.length_nil, Nat.zero_add] using
    (extra (C := C) tail).append (keep_top (C := C) [(C.choiceCode : V)] (C.rankCode : V) tail 0)

theorem save_choice (tail : V) : Effect C ([.extra 0] ++ selectWord 0 0) (neutral tail)
    (neutral (cantor (C.choiceCode : V) tail)) :=
  (extra (C := C) tail).append (select_formula (C := C) [] [] (C.choiceCode : V) (C.rankCode : V) tail 0)

theorem save_bundle {a b c : V} (left : c ≠ a) (right : c ≠ b) (tail : V) :
    Effect C ([.ax c a b 0] ++ nips 10 ++ saveTop 0) (neutral tail)
      (neutral (cantor ((axiomEncoding C).bundle a b c) tail)) := by
  let top := (axiomEncoding C).bundle a b c
  let others := (axiomEncoding C).heads a b c 0 ++ [modelTag 4 2 a 0]
  have ax : Effect C [.ax c a b 0] (neutral tail) ⟨top, (others ++ [0]).foldr cantor tail, 0, 0⟩ := by
    apply Effect.single
    simp [execute, axioms, neutral, top, others, List.foldr_append, left, right]
  have kept := keep_top (C := C) others top tail 0
  have length : others.length + 1 = 10 := by simp only [others, List.length_append, heads_length, List.length_singleton]
  rw [length] at kept
  simpa only [List.append_assoc] using ax.append kept

theorem save_head {a b c x f : V} (member : f ∈ (axiomEncoding C).heads a b c x) :
    ∃ word : List (Command V), ∀ tail, Effect C word (neutral tail) (neutral (cantor f tail)) := by
  obtain ⟨before, after, split⟩ := List.mem_iff_append.mp member
  let rest := after ++ [modelTag 4 2 a 0]
  let top := if c = a ∨ c = b then 0 else (axiomEncoding C).bundle a b c
  refine ⟨[.ax c a b x] ++ selectWord before.length rest.length, fun tail => ?_⟩
  have ax : Effect C [.ax c a b x] (neutral tail) ⟨top, (before ++ f :: rest ++ [0]).foldr cantor tail, 0, 0⟩ := by
    apply Effect.single
    simp [execute, axioms, neutral, List.foldr_append, split, rest, top]
  exact ax.append (select_formula (C := C) before rest f top tail 0)

def generalizeWord (label : V) : List (Command V) := [.nip 0, .ax label label 0 0] ++ selectWord 8 0

theorem generalize (label form tail : V) : Effect C (generalizeWord label) (neutral (cantor form tail))
    (neutral (cantor (modelTag 4 2 label form) tail)) := by
  let heads := (axiomEncoding C).heads label form label 0
  let general := modelTag 4 2 label form
  have read := pop_head (C := C) 0 form tail 0 0
  have ax : Effect C [.ax label label 0 0] ⟨0, tail, 0, form⟩
      ⟨0, (heads ++ [general, 0]).foldr cantor tail, 0, 0⟩ := by
    apply Effect.single
    simp [execute, axioms, List.foldr_append, heads, general]
  have selected := select_formula (C := C) heads [] general 0 tail 0
  have length : heads.length = 8 := heads_length C _ _ _ _
  rw [length] at selected
  simp only [List.length_nil, List.append_assoc, List.cons_append, List.nil_append] at selected
  exact read.append (ax.append selected)

def detachWord (b : V) : List (Command V) := [.nip 0, .drop 0, .nip 0, .nip 0, .mp b, .nip 0] ++ saveTop b

theorem detach (a b tail : V) : Effect C (detachWord b) (neutral (cantor a (cantor (modelTag 4 0 a b) tail)))
    (neutral (cantor b tail)) := by
  let conditional := modelTag 4 0 a b
  have read := pop_head (C := C) 0 a (cantor conditional tail) 0 0
  have load : Effect C [.drop 0] ⟨0, cantor conditional tail, 0, a⟩
      ⟨a, cantor 0 (cantor conditional tail), 0, a⟩ := Effect.single (by simp [execute])
  have first := pop_head (C := C) a 0 (cantor conditional tail) 0 a
  have second := pop_head (C := C) a conditional tail 0 0
  have applyMp : Effect C [.mp b] ⟨a, tail, 0, conditional⟩ ⟨b, cantor 0 tail, b, 0⟩ :=
    Effect.single (by simp [execute, conditional])
  have erase := pop_head (C := C) b 0 tail b 0
  exact read.append (load.append (first.append (second.append (applyMp.append (erase.append (save_top (C := C) b tail b 0))))))

end I0_387Native.ProofCommands
