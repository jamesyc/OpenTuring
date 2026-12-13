module
public import OpenTuring.SetTheory.Rank.TaggingLogic

@[expose] public section


open OpenTuring.SetTheory.Coding.FormulaWords

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory
namespace OpenTuring.SetTheory.RankStage

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Coding.AssignmentCode (Domain)
open OpenTuring.SetTheory.Coding.SetElementarity (domainMem)
open OpenTuring.FirstOrder.MembershipFragment (rename rename_eval)
open OpenTuring.SetTheory (boundedPreimage)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "Point" => Domain (fun (x y : V) => x ∈ y)

/-- Every input in the first argument has an edge to some element of
the carrier. The other arguments are the relation code and its two tags. -/
def rankWitnessFormula : Formula 5 := .universal (.imp (.mem 0 1)
  (.ex ((.mem 0 4 : Formula 7).conjunction (rename encodedEdgeFormula ![1, 0, 3, 5, 6]))))

theorem rankWitnessFormula_eval {D : V} (transitive : IsTransitive D) (v : Fin 5 → Point D)
    (known : ∀ t ∈ (v 0).val, ∀ y ∈ (v 2).val, taggedPair (v 3).val (v 4).val t y ∈ D) :
    rankWitnessFormula.eval (domainMem D) v ↔ ∀ t ∈ (v 0).val, ∃ y ∈ (v 2).val,
      taggedPair (v 3).val (v 4).val t y ∈ (v 1).val := by
  have reads (t y : Point D) (ht : t.val ∈ (v 0).val) (hy : y.val ∈ (v 2).val) :
      (rename encodedEdgeFormula (![1, 0, 3, 5, 6] : Fin 5 → Fin 7)).eval (domainMem D)
        (Fin.cases y (Fin.cases t v)) ↔ taggedPair (v 3).val (v 4).val t.val y.val ∈ (v 1).val := by
    rw [rename_eval]
    exact encodedEdgeFormula_eval transitive _ (known t.val ht y.val hy)
  simp only [rankWitnessFormula, Formula.eval_universal, Formula.eval, Formula.eval_conjunction]
  constructor
  · intro h t ht
    let input : Point D := ⟨t, transitive.transitive _ (v 0).property t ht⟩
    obtain ⟨y, hy, edge⟩ := h input ht
    exact ⟨y.val, hy, (reads input y ht hy).mp edge⟩
  · intro h t ht
    obtain ⟨y, hy, edge⟩ := h t.val ht
    let output : Point D := ⟨y, transitive.transitive _ (v 2).property y hy⟩
    exact ⟨output, hy, (reads t output ht hy).mpr edge⟩

def preimageCandidate : Formula 8 := .ex ((.mem 0 4 : Formula 9).conjunction
  ((rename preimageFormula ![0, 5, 1, 6]).conjunction (rename encodedEdgeFormula ![1, 0, 3, 7, 8])))

private theorem preimageCandidate_eval {D : V} (transitive : IsTransitive D) (v : Fin 7 → Point D) (t : Point D)
    (bounded : boundedPreimage (v 3).val t.val (v 4).val ∈ (v 2).val)
    (known : taggedPair (v 5).val (v 6).val t.val (boundedPreimage (v 3).val t.val (v 4).val) ∈ D) :
    preimageCandidate.eval (domainMem D) (Fin.cases t v) ↔
      taggedPair (v 5).val (v 6).val t.val (boundedPreimage (v 3).val t.val (v 4).val) ∈ (v 1).val := by
  let out : Point D := ⟨_, transitive.transitive _ (v 2).property _ bounded⟩
  have preimage (y : Point D) :
      (rename preimageFormula (![0, 5, 1, 6] : Fin 4 → Fin 9)).eval (domainMem D) (Fin.cases y (Fin.cases t v)) ↔
        y.val = out.val := by
    rw [rename_eval]
    exact preimageFormula_eval transitive _
  have edge : (rename encodedEdgeFormula (![1, 0, 3, 7, 8] : Fin 5 → Fin 9)).eval
      (domainMem D) (Fin.cases out (Fin.cases t v)) ↔
        taggedPair (v 5).val (v 6).val t.val out.val ∈ (v 1).val := by
    rw [rename_eval]
    exact encodedEdgeFormula_eval transitive _ known
  simp only [preimageCandidate, Formula.eval, Formula.eval_conjunction, preimage]
  constructor
  · rintro ⟨y, _, same, found⟩
    have eq : y = out := Subtype.ext same
    subst y
    exact edge.mp found
  · exact fun found => ⟨out, bounded, rfl, edge.mpr found⟩

/-- This formula characterizes the measured event produced by applying
the bounded inverse-image selection to inputs from the carrier. -/
def preimageEventFormula : Formula 7 := .universal (.imp (.mem 0 3)
  ((Formula.imp (.mem 0 1) preimageCandidate).conjunction (.imp preimageCandidate (.mem 0 1))))

theorem preimageEventFormula_eval {D : V} (transitive : IsTransitive D) (v : Fin 7 → Point D)
    (bounded : ∀ t ∈ (v 2).val, boundedPreimage (v 3).val t (v 4).val ∈ (v 2).val)
    (known : ∀ t ∈ (v 2).val,
      taggedPair (v 5).val (v 6).val t (boundedPreimage (v 3).val t (v 4).val) ∈ D) :
    preimageEventFormula.eval (domainMem D) v ↔ ∀ t ∈ (v 2).val,
      t ∈ (v 0).val ↔ taggedPair (v 5).val (v 6).val t (boundedPreimage (v 3).val t (v 4).val) ∈ (v 1).val := by
  simp only [preimageEventFormula, Formula.eval, Formula.eval_universal, Formula.eval_conjunction]
  constructor
  · intro h t ht
    let pt : Point D := ⟨t, transitive.transitive _ (v 2).property t ht⟩
    exact (Iff.intro (h pt ht).1 (h pt ht).2).trans
      (preimageCandidate_eval transitive v pt (bounded t ht) (known t ht))
  · intro h t ht
    have result := (h t.val ht).trans (preimageCandidate_eval transitive v t (bounded t.val ht) (known t.val ht)).symm
    exact ⟨result.mp, result.mpr⟩

def preimageMemCandidate : Formula 6 := .ex ((.mem 0 3 : Formula 7).conjunction
  (.ex ((.mem 0 4 : Formula 8).conjunction
    ((rename preimageFormula ![1, 5, 2, 6]).conjunction
      ((rename preimageFormula ![0, 5, 2, 7]).conjunction (.mem 1 0))))))

private theorem preimageMemCandidate_eval {D : V} (transitive : IsTransitive D) (v : Fin 5 → Point D) (t : Point D)
    (left : boundedPreimage (v 2).val t.val (v 3).val ∈ (v 1).val)
    (right : boundedPreimage (v 2).val t.val (v 4).val ∈ (v 1).val) :
    preimageMemCandidate.eval (domainMem D) (Fin.cases t v) ↔
      boundedPreimage (v 2).val t.val (v 3).val ∈ boundedPreimage (v 2).val t.val (v 4).val := by
  let a : Point D := ⟨_, transitive.transitive _ (v 1).property _ left⟩
  let b : Point D := ⟨_, transitive.transitive _ (v 1).property _ right⟩
  have readsL (p q : Point D) : (rename preimageFormula (![1, 5, 2, 6] : Fin 4 → Fin 8)).eval
      (domainMem D) (Fin.cases q (Fin.cases p (Fin.cases t v))) ↔ p.val = a.val := by
    rw [rename_eval]
    exact preimageFormula_eval transitive _
  have readsR (p q : Point D) : (rename preimageFormula (![0, 5, 2, 7] : Fin 4 → Fin 8)).eval
      (domainMem D) (Fin.cases q (Fin.cases p (Fin.cases t v))) ↔ q.val = b.val := by
    rw [rename_eval]
    exact preimageFormula_eval transitive _
  simp only [preimageMemCandidate, Formula.eval, Formula.eval_conjunction, readsL, readsR]
  constructor
  · rintro ⟨p, _, q, _, pEq, qEq, member⟩
    change p.val ∈ q.val at member
    rw [pEq, qEq] at member
    exact member
  · exact fun h => ⟨a, left, b, right, rfl, rfl, h⟩

def carrierEventFormula (test : Formula 6) : Formula 5 := .universal (.imp (.mem 0 2)
  ((Formula.imp (.mem 0 1) test).conjunction (.imp test (.mem 0 1))))

omit [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
private theorem carrierEventFormula_eval {D : V} (transitive : IsTransitive D) (v : Fin 5 → Point D)
    (test : Formula 6) (pred : V → Prop)
    (reads : ∀ p : Point D, p.val ∈ (v 1).val → (test.eval (domainMem D) (Fin.cases p v) ↔ pred p.val)) :
    (carrierEventFormula test).eval (domainMem D) v ↔ ∀ t ∈ (v 1).val, t ∈ (v 0).val ↔ pred t := by
  simp only [carrierEventFormula, Formula.eval, Formula.eval_universal, Formula.eval_conjunction]
  constructor
  · intro h t ht
    let p : Point D := ⟨t, transitive.transitive _ (v 1).property t ht⟩
    exact (Iff.intro (h p ht).1 (h p ht).2).trans (reads p ht)
  · intro h p hp
    have agrees := (h p.val hp).trans (reads p hp).symm
    exact ⟨agrees.mp, agrees.mpr⟩

/-- The measured event comparing two preimage representatives by membership.
Arguments are the event, carrier, lower rank and the two parameters. -/
def preimageMemEventFormula : Formula 5 := carrierEventFormula preimageMemCandidate

theorem preimageMemEventFormula_eval {D : V} (transitive : IsTransitive D) (v : Fin 5 → Point D)
    (left : ∀ t ∈ (v 1).val, boundedPreimage (v 2).val t (v 3).val ∈ (v 1).val)
    (right : ∀ t ∈ (v 1).val, boundedPreimage (v 2).val t (v 4).val ∈ (v 1).val) :
    preimageMemEventFormula.eval (domainMem D) v ↔ ∀ t ∈ (v 1).val,
      t ∈ (v 0).val ↔ boundedPreimage (v 2).val t (v 3).val ∈ boundedPreimage (v 2).val t (v 4).val := by
  exact carrierEventFormula_eval transitive v _ _ fun p hp =>
    preimageMemCandidate_eval transitive v p (left _ hp) (right _ hp)

/-- Read the event where a preimage takes a specified constant value. -/
def preimageConstantEventFormula : Formula 5 := carrierEventFormula (rename preimageFormula ![5, 3, 0, 4])

theorem preimageConstantEventFormula_eval {D : V} (transitive : IsTransitive D) (v : Fin 5 → Point D) :
    preimageConstantEventFormula.eval (domainMem D) v ↔ ∀ t ∈ (v 1).val,
      t ∈ (v 0).val ↔ (v 4).val = boundedPreimage (v 2).val t (v 3).val := by
  apply carrierEventFormula_eval transitive v
  intro p _
  rw [rename_eval]
  exact preimageFormula_eval transitive _

end OpenTuring.SetTheory.RankStage
