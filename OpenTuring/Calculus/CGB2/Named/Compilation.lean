module
public import OpenTuring.ClassicalProof.CGB2Iso
public import OpenTuring.ClassicalProof.Named.Hilbert
public import OpenTuring.Calculus.CGB2.Instantiation
@[expose] public section

namespace OpenTuring.Calculus.CGB2.Named
open OpenTuring.ClassicalProof.Named
open OpenTuring.ClassicalProof.CGB2Iso
open OpenTuring.Calculus.SevenHead.Generic

/-- The Cryptids natural-deduction compiler works over any extension closed
under the actual Hilbert rules. Its base lemmas remain library proofs. -/
def extensionLogic (P : Nat → Prop) (base : ∀ {p}, OpenTuring.ClassicalProof.Named.CGB2Proof p → P p)
    (mp : ∀ {a b}, P a → P (OpenTuring.ClassicalProof.Named.cI a b) → P b)
    (gen : ∀ x {a}, P a → P (OpenTuring.ClassicalProof.Named.cQ x a)) : Logic Nat := CommutingLogic.toLogic {
  imp := OpenTuring.ClassicalProof.Named.cI
  mem := OpenTuring.ClassicalProof.Named.cM
  eq := OpenTuring.ClassicalProof.Named.cE
  all := OpenTuring.ClassicalProof.Named.cQ
  bot := OpenTuring.ClassicalProof.Named.cF
  Prov := P
  mp := mp
  gen := gen
  k a b := base (gb2_cK a b)
  s a b c := base (gb2_cS a b c)
  peirce a b := base (gb2_cPeirce a b)
  r2 x a b := base (.mp (gb2_cSwap _ _ _) (gb2_cAxA1 a x b))
  h1 x a := base (gb2_cAxA6 x a)
  h2 x y a := base (.axA5' y x a) }

variable {P : Nat → Prop} (base : ∀ {p}, OpenTuring.ClassicalProof.Named.CGB2Proof p → P p)
  (mp : ∀ {a b}, P a → P (OpenTuring.ClassicalProof.Named.cI a b) → P b)
  (gen : ∀ x {a}, P a → P (OpenTuring.ClassicalProof.Named.cQ x a))

/-- Uniform proof translation, including hypotheses and eigenvariable rules.
The axiom premise names exactly the source theory being translated. -/
theorem compile_nd {Ax : FOFormula → Prop}
    (axioms : ∀ φ, Ax φ → P (toCGB2 φ)) {Γ : List FOFormula} {φ : FOFormula}
    (d : ND Ax Γ φ) :
    (extensionLogic P base mp gen).Ctx (Γ.map toCGB2) (toCGB2 φ) := by
  let L := extensionLogic P base mp gen
  induction d with
  | ax ha => exact .thm (axioms _ ha)
  | hyp h => exact .hyp (List.mem_map.mpr ⟨_, h, rfl⟩)
  | weaken sub _ ih =>
    exact ih.cut fun _ h => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h
      exact .hyp (List.mem_map.mpr ⟨p, sub p hp, rfl⟩)
  | impI _ ih => exact ih.deduction
  | impE _ _ ih₁ ih₂ => exact .mp ih₂ ih₁
  | efq => exact .thm (base (gb2_cExFalso _))
  | dne => exact .thm (base (gb2_cDne _))
  | @allI Γ x φ fresh _ ih =>
    apply ih.generalize x
    intro c hc
    obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hc
    exact base (gb2_vacQuant_form x ψ (fresh ψ hψ))
  | @allE Γ x y φ hx hy _ ih => exact .mp ih (.thm (base (gb2_allElim_form x y φ hx hy)))
  | @allDist Γ x φ ψ => exact .thm (L.r2 x _ _)
  | eqRefl x => exact .thm (base (gb2_cEqM_refl x))
  | eqTrans x y z => exact .thm (base (gb2_cEqM_trans x y z))
  | eqMemL x y z => exact .thm (base (gb2_cEqM_memL x y z))
  | eqMemR x y z => exact .thm (base (gb2_cEqM_memR x y z))

/-- No diagonal raw membership atom occurs in the formula. This is a
syntactic property of an AST, not an assumption about a membership model. -/
def Separated : OpenTuring.Calculus.CGB2.Primitive.Formula → Prop
  | .F => True
  | .I p q => Separated p ∧ Separated q
  | .Q _ p => Separated p
  | .N x y | .E x y => x ≠ y

/-- Both formula constructors and variable labels follow the exact native
Cantor involution. `E` is excluded by `raw_compilation`'s purity hypothesis. -/
def named : OpenTuring.Calculus.CGB2.Primitive.Formula → FOFormula
  | .F => .bot
  | .I p q => .imp (named p) (named q)
  | .Q x p => .all (sw x) (named p)
  | .N x y => .not (.mem (sw x) (sw y))
  | .E x y => .not (.eq (sw x) (sw y))

private abbrev L := extensionLogic OpenTuring.ClassicalProof.Named.CGB2Proof (fun h => h) (fun a h => .mp h a) OpenTuring.ClassicalProof.Named.CGB2Proof.gen

/-- Raw positive membership and the compiler's diagonal-safe membership
agree whenever the two syntactic labels differ. -/
theorem membership_wrapper (x y : Nat) (different : x ≠ y) :
    OpenTuring.ClassicalProof.Named.CGB2Proof (OpenTuring.ClassicalProof.Named.cI (cMt x y) (cMem x y)) ∧ OpenTuring.ClassicalProof.Named.CGB2Proof (OpenTuring.ClassicalProof.Named.cI (cMem x y) (cMt x y)) :=
  ⟨t_mt_to_memW (max x y + 1) (max x y + 2) x y different
      (by omega) (by omega) (by omega) (by omega) (by omega),
    t_memW_to_mt (max x y + 1) (max x y + 2) x y different
      (by omega) (by omega) (by omega) (by omega) (by omega)⟩

/-- The defined equality compares both membership positions. Exposing this
sentence is necessary when extracting an ordinary model with actual equality. -/
def equalityDefinition (x y : Nat) : FOFormula :=
  let u := max x y + 1
  .iff (.eq x y) (.all u (.and (.iff (.mem u x) (.mem u y)) (.iff (.mem x u) (.mem y u))))

theorem equalityDefinition_proof (x y : Nat) : OpenTuring.ClassicalProof.Named.CGB2Proof (toCGB2 (equalityDefinition x y)) := by
  let u := max x y + 1
  have wrap (a b : Nat) (h : a ≠ b) : L.Ctx [] (L.iff (cMt a b) (cMem a b)) :=
    .andIntro (.thm (membership_wrapper a b h).1) (.thm (membership_wrapper a b h).2)
  have iffCongr {a b a' b' : Nat} (p : L.Ctx [] (L.iff a a')) (q : L.Ctx [] (L.iff b b')) :
      L.Ctx [] (L.iff (L.iff a b) (L.iff a' b')) :=
    (p.impCongr q).andCongr (q.impCongr p)
  have body := (iffCongr (wrap u x (by dsimp [u]; omega)) (wrap u y (by dsimp [u]; omega))).andCongr
    (iffCongr (wrap x u (by dsimp [u]; omega)) (wrap y u (by dsimp [u]; omega)))
  have result := L.allIff u body.empty
  simpa only [equalityDefinition, toCGB2, cEqM, cEqMu, cIff, cAnd, L, extensionLogic, CommutingLogic.toLogic,
    Codes.iff, Codes.and, Codes.neg, u] using result

/-- Reusable conversion of literal pure ASTs to the ordinary compiler's
representation. The only atom side condition is checked once on the AST. -/
theorem raw_compilation (p : OpenTuring.Calculus.CGB2.Primitive.Formula)
    (pure : p.Pure) (separated : Separated p) :
    OpenTuring.ClassicalProof.Named.CGB2Proof (OpenTuring.ClassicalProof.Named.cI (sw p.code) (toCGB2 (named p))) ∧
    OpenTuring.ClassicalProof.Named.CGB2Proof (OpenTuring.ClassicalProof.Named.cI (toCGB2 (named p)) (sw p.code)) := by
  induction p with
  | F => simpa only [OpenTuring.Calculus.CGB2.Primitive.Formula.code, sw_two, named, toCGB2]
      using And.intro (gb2_cId OpenTuring.ClassicalProof.Named.cF) (gb2_cId OpenTuring.ClassicalProof.Named.cF)
  | I p q hp hq =>
    obtain ⟨p₁, p₂⟩ := hp pure.1 separated.1
    obtain ⟨q₁, q₂⟩ := hq pure.2 separated.2
    have pi : L.Ctx [] (L.iff (sw p.code) (toCGB2 (named p))) := .andIntro (.thm p₁) (.thm p₂)
    have qi : L.Ctx [] (L.iff (sw q.code) (toCGB2 (named q))) := .andIntro (.thm q₁) (.thm q₂)
    simpa only [OpenTuring.Calculus.CGB2.Primitive.Formula.code, sw_cI_sw, named, toCGB2, L, extensionLogic, CommutingLogic.toLogic]
      using And.intro (pi.impCongr qi).andLeft.empty (pi.impCongr qi).andRight.empty
  | Q x p hp =>
    obtain ⟨p₁, p₂⟩ := hp pure separated
    simpa only [OpenTuring.Calculus.CGB2.Primitive.Formula.code, sw_cQ_sw, named, toCGB2]
      using And.intro (gb2_cRM (sw x) _ _ p₁) (gb2_cRM (sw x) _ _ p₂)
  | N x y =>
    obtain ⟨forward, backward⟩ := membership_wrapper (sw x) (sw y) (fun h => separated (sw_inj h))
    have a : L.Ctx [cMem (sw x) (sw y), OpenTuring.ClassicalProof.Named.cM (sw y) (sw x)] OpenTuring.ClassicalProof.Named.cF :=
      .mp (Logic.Ctx.head.up _) (.mp .head (.thm backward))
    have b : L.Ctx [L.neg (OpenTuring.ClassicalProof.Named.cM (sw y) (sw x)), L.neg (cMem (sw x) (sw y))] OpenTuring.ClassicalProof.Named.cF :=
      .mp (.mp .head (.thm forward)) (Logic.Ctx.head.up _)
    simpa only [OpenTuring.Calculus.CGB2.Primitive.Formula.code, sw_cM_sw, named, toCGB2,
      L, extensionLogic, CommutingLogic.toLogic, Codes.neg]
      using And.intro a.deduction.deduction.empty b.byContra.deduction.empty
  | E x y => exact pure.elim

end OpenTuring.Calculus.CGB2.Named
