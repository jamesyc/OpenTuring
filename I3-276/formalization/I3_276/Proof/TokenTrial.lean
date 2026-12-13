module
public import OpenTuring.Search.RewriteClosure
public import OpenTuring.Rewriting.Encoded
public import I3_276.Proof.PackedCalibration
public import I3_276.Calculus.SharedSuffix
@[expose] public section

open OpenTuring.Theory.I3

open OpenTuring

open OpenTuring.Rewriting.Encoded
open OpenTuring.Rewriting
open OpenTuring.Encoding.Words OpenTuring.Encoding.Words.Cantor

namespace I3_276.TokenTrial

open OpenTuring.Calculus.RelationEquations.Guarded.Templates
open PackedCaptures (fields PackedDerives)
open Calculus.SharedSuffix OpenTuring.Rewriting.Encoded.ForestPrefix

def extraRows : List Equation :=
  [guarded_bundle, stage_equation, boolean_left, domain, boolean_right, domain_closure, membership_seed]

inductive Branch where
  | full (e : Equation) (listed : e ∈ extraRows)
  | identity | converse | assoc

def words (e : Branch) (w : Nat) : List Token × List Token :=
  let a := fields w 0
  match e with
  | .full e _ => (((Calculus.pattern e.1).instantiate (fields w)).tokens,
      ((Calculus.pattern e.2).instantiate (fields w)).tokens)
  | .identity => ((prod a (.app 4 [])).tokens, a.tokens)
  | .converse => (word (converseLeft a), word (converseRight a))
  | .assoc => (word (assocLeft a), word (assocRight a))

def afterA (w : Nat) : Nat := (OpenTuring.Equational.scanRaw 0 (OpenTuring.Encoding.Pairing.Cantor.unpair w).2 1).2

def Allowed : Branch → Nat → Prop
  | .identity, w => afterA w = 0
  | .assoc, w => afterA w ≠ 0
  | _, _ => True

def orient {α : Type} (reverse : Bool) (pair : α × α) : α × α :=
  if reverse then (pair.2, pair.1) else pair

abbrev accepted := OpenTuring.Rewriting.Encoded.acceptTokens

def NumericStep (old proposal : Nat) : Prop :=
  ∃ (branch : Branch) (reverse : Bool) (w position : Nat), Allowed branch w ∧
    let sides := orient reverse (words branch w)
    accepted position old proposal sides.1 sides.2 = true

private def Restores (left right : List Token) : Prop :=
  ∀ (s : RawTerm) (outside tail : List Token), s.tokens ++ outside = left ++ tail →
    ∃ t : RawTerm, t.tokens ++ outside = right ++ tail ∧ PackedDerives s t

private theorem full_restore (s t : RawTerm) (h : PackedDerives s t) : Restores s.tokens t.tokens := by
  intro u outside tail eq
  obtain ⟨rfl, rfl⟩ := RawTerm.prefix_unique eq
  exact ⟨t,rfl,h⟩

private theorem extra_mem {e : Equation} (h : e ∈ extraRows) : e ∈ equations := by
  simp only [extraRows, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [equations]

private theorem con_law (a b : RawTerm) : PackedDerives (nand (conv a) (conv b)) (conv (nand a b)) := by
  obtain ⟨w, h₁, h₂, _⟩ := PackedCaptures.fields_coverage.ordinary a b a
  have instance_ := PackedDerives.row (e := converse_nand) (by simp [equations]) w
  change PackedDerives (nand (conv (fields w 0)) (conv (fields w 1)))
    (conv (nand (fields w 0) (fields w 1))) at instance_
  rwa [h₁,h₂] at instance_

private theorem assoc_law (a b c : RawTerm) : PackedDerives (prod a (prod b c)) (prod (prod a b) c) := by
  obtain ⟨w, h₁, h₂, h₃⟩ := PackedCaptures.fields_coverage.ordinary a b c
  have instance_ := PackedDerives.row (e := product_assoc) (by simp [equations]) w
  change PackedDerives (prod (fields w 0) (prod (fields w 1) (fields w 2)))
    (prod (prod (fields w 0) (fields w 1)) (fields w 2)) at instance_
  rwa [h₁,h₂,h₃] at instance_

private theorem restore (e : Branch) (w : Nat) (rev : Bool) :
    Restores (orient rev (words e w)).1 (orient rev (words e w)).2 := by
  cases e with
  | full e he =>
    have eq := PackedDerives.row (e := e) (extra_mem he) w
    cases rev
    · exact full_restore _ _ eq
    · exact full_restore _ _ eq.symm
  | identity =>
    have eq := PackedDerives.row (e := right_identity) (by simp [equations]) w
    cases rev
    · exact full_restore _ _ eq
    · exact full_restore _ _ eq.symm
  | converse =>
    cases rev
    · intro s outside tail hit
      obtain ⟨b,rfl,rfl⟩ := recover_converse_left hit
      refine ⟨_,?_,con_law _ b⟩
      simp [orient,words,conv,Calculus.SharedSuffix.nand,word,converseRight,RawTerm.tokens_app,List.append_assoc]
    · intro s outside tail hit
      obtain ⟨b,rfl,rfl⟩ := recover_converse_right hit
      refine ⟨_,?_,(con_law _ b).symm⟩
      simp [orient,words,conv,Calculus.SharedSuffix.nand,word,converseLeft,RawTerm.tokens_app,List.append_assoc]
  | assoc =>
    cases rev
    · intro s outside tail hit
      obtain ⟨b,c,rfl,rfl⟩ := recover_assoc_left hit
      refine ⟨_,?_,assoc_law _ b c⟩
      simp [orient,words,prod,word,assocRight,RawTerm.tokens_app,List.append_assoc]
    · intro s outside tail hit
      obtain ⟨b,c,rfl,rfl⟩ := recover_assoc_right hit
      refine ⟨_,?_,(assoc_law _ b c).symm⟩
      simp [orient,words,prod,word,assocLeft,RawTerm.tokens_app,List.append_assoc]

private theorem words_nonempty (e : Branch) (w : Nat) (rev : Bool) :
    (orient rev (words e w)).1 ≠ [] := by
  cases e <;> cases rev <;> first | exact RawTerm.not_empty _ | exact List.cons_ne_nil _ _

theorem no_step_zero (proposal : Nat) : ¬ NumericStep 0 proposal := by
  rintro ⟨e,r,w,n,_,hit⟩
  let p := orient r (words e w)
  change accepted n 0 proposal p.1 p.2 = true at hit
  cases h : compareRawPrefix n 0 proposal with
  | none => simp [accepted,OpenTuring.Rewriting.Encoded.acceptTokens,h] at hit
  | some v =>
    obtain ⟨x,y⟩ := v
    have hx := (OpenTuring.Encoding.Words.Cantor.compareRawPrefix_incumbent ([] : List Token) h).1
    have hx' : x = 0 := by simpa [encodeTokens] using hx
    subst x
    have ne := words_nonempty e w r
    change p.1 ≠ [] at ne
    cases seqEq : p.1 with
    | nil => exact ne seqEq
    | cons tok ts => simp [accepted,OpenTuring.Rewriting.Encoded.acceptTokens,h,seqEq,encodeTokens,OpenTuring.Encoding.Words.Cantor.matchTokens_empty] at hit

/-- A successful comparison against a syntactically valid incumbent produces
a syntactically valid term and a derivation in the actual coupled calculus. -/
theorem numericStep_sound (old : RawTerm) {proposal : Nat} (step : NumericStep old.encode proposal) :
    ∃ out : RawTerm, out.encode = proposal ∧ PackedDerives old out := by
  obtain ⟨branch, rev, w, n, _, checked⟩ := step
  obtain ⟨ctx, src, dst, eq, code, related⟩ :=
    OpenTuring.Rewriting.Encoded.acceptTokens_sound n proposal old (words_nonempty branch w rev)
      (restore branch w rev) checked
  exact ⟨ctx.fill dst, code, eq.symm ▸ OpenTuring.Calculus.RelationEquations.Guarded.Dictionary.ProvesFrom.context ctx related⟩

/-- A rewrite inside a context, with any elided final subtrees represented by
the common remainder of the two local words. -/
private def Witness (s t : RawTerm) : Prop :=
  ∃ (e : Branch) (rev : Bool) (w : Nat) (ctx : RawContext) (x y : RawTerm) (tail : List Token),
    Allowed e w ∧ s = ctx.fill x ∧ t = ctx.fill y ∧
    x.tokens = (orient rev (words e w)).1 ++ tail ∧
    y.tokens = (orient rev (words e w)).2 ++ tail

private instance : Std.Symm Witness where
  symm _ _ h := by
    obtain ⟨e,r,w,k,x,y,tail,allowed,src,dst,left,right⟩ := h
    refine ⟨e,!r,w,k,y,x,tail,allowed,dst,src,?_,?_⟩ <;> cases r <;> assumption

private theorem witness_under (outer : RawContext) {s t} (h : Witness s t) :
    Witness (outer.fill s) (outer.fill t) := by
  obtain ⟨e,r,w,k,x,y,tail,allowed,rfl,rfl,left,right⟩ := h
  exact ⟨e,r,w,outer.compose k,x,y,tail,allowed,(outer.compose_fill k x).symm,
    (outer.compose_fill k y).symm,left,right⟩

private theorem at_a (a : RawTerm) (suffixA : Nat) :
    ∃ w, fields w 0 = a ∧ afterA w = suffixA := by
  obtain ⟨w, eq, suffix⟩ := PackedCaptures.ordinary_coverage a a a suffixA
  have same := ((PackedCaptures.coordinates w).capture_tokens 0).trans (Prod.mk.inj eq).1
  refine ⟨w,?_,suffix⟩
  exact (RawTerm.prefix_unique (xs := []) (ys := []) (by simpa [fields] using same)).1

private theorem row_witness (e : Equation) (he : e ∈ equations) (w : Nat) :
    Witness ((Calculus.pattern e.1).instantiate (fields w)) ((Calculus.pattern e.2).instantiate (fields w)) := by
  have split : e ∈ extraRows ∨ e = right_identity ∨ e = converse_nand ∨ e = product_assoc := by
    simp only [equations, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [extraRows]
  rcases split with full | rfl | rfl | rfl
  · refine ⟨.full e full,false,w,.hole,_,_,[],trivial,rfl,rfl,?_,?_⟩ <;>
      simp [orient,words]
  · obtain ⟨v,same,allowed⟩ := at_a (fields w 0) 0
    refine ⟨.identity,false,v,.hole,_,_,[],allowed,rfl,rfl,?_,?_⟩ <;>
      simp only [words,orient,Bool.false_eq_true,↓reduceIte,List.append_nil,same] <;> rfl
  · let a := fields w 0
    let b := fields w 1
    refine ⟨.converse,false,w,.hole,_,_,b.tokens,trivial,rfl,rfl,?_,?_⟩
    · change (Calculus.SharedSuffix.nand (conv a) (conv b)).tokens = word (converseLeft a) ++ b.tokens
      simp [Calculus.SharedSuffix.nand,conv,converseLeft,word,RawTerm.tokens_app,List.append_assoc]
    · change (conv (Calculus.SharedSuffix.nand a b)).tokens = word (converseRight a) ++ b.tokens
      simp [Calculus.SharedSuffix.nand,conv,converseRight,word,RawTerm.tokens_app]
  · let a := fields w 0
    let b := fields w 1
    let c := fields w 2
    obtain ⟨v,same,after⟩ := at_a a 1
    have allowed : Allowed .assoc v := by change afterA v ≠ 0; omega
    refine ⟨.assoc,false,v,.hole,_,_,b.tokens ++ c.tokens,allowed,rfl,rfl,?_,?_⟩
    · change (prod a (prod b c)).tokens = word (assocLeft (fields v 0)) ++ _
      simp [same,prod,assocLeft,word,RawTerm.tokens_app,List.append_assoc]
    · change (prod (prod a b) c).tokens = word (assocRight (fields v 0)) ++ _
      simp [same,prod,assocRight,word,RawTerm.tokens_app,List.append_assoc]

private theorem witness_numeric {s t} (h : Witness s t) : NumericStep s.encode t.encode := by
  obtain ⟨e,r,w,ctx,x,y,tail,ok,rfl,rfl,left,right⟩ := h
  refine ⟨e,r,w,ctx.parts.1.length,ok,?_⟩
  simp only [RawTerm.encode,ctx.tokens_fill,left,right,List.append_assoc,
    OpenTuring.Encoding.Words.Cantor.encodeTokens_append,accepted,OpenTuring.Rewriting.Encoded.acceptTokens,OpenTuring.Encoding.Words.Cantor.compareRawPrefix_encoded,
    OpenTuring.Encoding.Words.Cantor.matchTokens_encoded,beq_self_eq_true,Id.run_pure]

private theorem chain_complete {s t} (h : PackedDerives s t) :
    Relation.ReflTransGen Witness s t := by
  induction h with
  | refl => exact .refl
  | symm _ ih => exact Std.Symm.symm _ _ ih
  | trans _ _ lhs rhs => exact lhs.trans rhs
  | row he w =>
    obtain ⟨e, listed, rfl⟩ := List.mem_map.mp he
    exact .single (row_witness e listed w)
  | context ctx _ ih => exact ih.lift ctx.fill (fun _ _ h => witness_under ctx h)

/-- A finite chain of accepted numerical trials reaches the exact target
iff the packed ground calculus derives it. -/
theorem numeric_acceptance_iff :
    Relation.ReflTransGen NumericStep 4 1 ↔ PackedDerives (.app 1 []) (.app 0 []) := by
  have d : (RawTerm.app 1 []).encode = 4 := by decide +kernel
  have j : (RawTerm.app 0 []).encode = 1 := by decide +kernel
  rw [←d,←j]
  exact OpenTuring.Search.encoded_chain_iff RawTerm.encode RawTerm.encode_injective
    (derives := PackedDerives) .refl (fun h k => h.trans k)
    (fun s {_} h => numericStep_sound s h) (fun h => (chain_complete h).lift RawTerm.encode (fun _ _ k => witness_numeric k)) _ _

/-- External calibration of the optimized, finite numerical trial relation. -/
theorem no_acceptance_iff_consistency :
    (¬ Relation.ReflTransGen NumericStep 4 1) ↔ OpenTuring.Theory.I3.ZFCI3Consistent :=
  (not_congr numeric_acceptance_iff).trans PackedCaptures.packed_underivability_iff_consistency

end I3_276.TokenTrial
