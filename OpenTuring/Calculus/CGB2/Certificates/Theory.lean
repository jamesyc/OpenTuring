module
public import OpenTuring.Calculus.CGB2.Certificates.PA
public import OpenTuring.Arithmetic.Presentation.CraigPadding
public import OpenTuring.Calculus.SevenHead.Internal.CGB2Recode
public import OpenTuring.Calculus.SevenHead.Internal.Tait.Sequent
public import OpenTuring.Arithmetic.CodeFunction
@[expose] public section

namespace OpenTuring.Calculus.CGB2.Certificates.Theory
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open OpenTuring.Internal OpenTuring.Internal.Tait
open OpenTuring.ClassicalProof.Arithmetic OpenTuring.Arithmetic.Model
open OpenTuring.Calculus.CGB2.Certificates.Formula

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- A finite implication impPrefix is interpreted structurally. Its large
standard codes remain symbolic parameters throughout the proofs. -/
noncomputable def impPrefix : List Nat → V → V
  | [], p => p
  | a :: rest, p => node 4 (a : V) (impPrefix rest p)

noncomputable def prefixGraph : List Nat → 𝚺ᴬ₁.Semisentence 2
  | [] => .mkSigma “out p. out = p”
  | a :: rest => .mkSigma “out p. ∃ q, !(prefixGraph rest) q p ∧ !nodeGraph out 4 ↑a q”

theorem prefix_defined (premises : List Nat) :
    𝚺ᴬ₁-Function₁ (impPrefix (V := V) premises) via prefixGraph premises := by
  induction premises with
  | nil => exact .mk fun v => by simp [prefixGraph,impPrefix]
  | cons a rest ih =>
    exact .mk fun v => by
      simp [prefixGraph,impPrefix,ih.iff,Semiformula.eval_substs,Matrix.comp_vecCons',
        Function.comp_def,nodeGraph_eval_vector,val_numeral_empty]

/-- The exact native target of a Foundation formula, with a finite closed
axiom impPrefix. `G` can be identity or an arithmetic interpretation. -/
noncomputable def target (premises : List Nat) (G : OpenTuring.Arithmetic.CodeFunction) (p : V) : V :=
  impPrefix premises (CGB2Recode.recode (chiS 0 (G.f V p)))

noncomputable def targetGraph (premises : List Nat) (G : OpenTuring.Arithmetic.CodeFunction) : 𝚺ᴬ₁.Semisentence 2 :=
  .mkSigma “out p. ∃ t, !G.graph t p ∧ ∃ c, !chiSDef c 0 t ∧
    ∃ q, !CGB2Recode.graph q c ∧ !(prefixGraph premises) out q”

theorem target_defined (premises : List Nat) (G : OpenTuring.Arithmetic.CodeFunction) :
    𝚺ᴬ₁-Function₁ (target (V := V) premises G) via targetGraph premises G := by
  have := G.defined V
  exact .mk fun v => by
    simp [targetGraph,target,(prefix_defined premises).iff,
      CGB2Recode.recode_defined.iff,OpenTuring.Internal.Tait.Disj.chiS_defined.iff]

noncomputable def certificateFormula (premises : List Nat) (G : OpenTuring.Arithmetic.CodeFunction) : 𝚫ᴬ₁.Semisentence 2 :=
  .mkDelta
    (.mkSigma “source evidence. ∃ t, !(targetGraph premises G) t source ∧ !check.sigma evidence t”)
    (.mkPi “source evidence. ∀ t, !(targetGraph premises G) t source → !check.pi evidence t”)

theorem certificate_defined (premises : List Nat) (G : OpenTuring.Arithmetic.CodeFunction) :
    𝚫ᴬ₁-Relation (fun source evidence : V => certified evidence (target premises G source))
      via certificateFormula premises G := .mk <| by
  have correct (evidence t : V) : check.pi.val.Evalb ![evidence,t] ↔ certified evidence t :=
    (check_proper (V := V)).iff' _ |>.trans (check_eval _ _)
  constructor <;> intro v <;>
    simp [certificateFormula,(target_defined premises G).iff,
      Bounding.HierarchySymbol.Semiformula.val_sigma,check_eval,correct]

noncomputable def certificates (premises : List Nat) (G : OpenTuring.Arithmetic.CodeFunction) :
    OpenTuring.Arithmetic.Craig.CertificateCheck :=
  ⟨certificateFormula premises G,fun V _ _ => (certificate_defined premises G (V := V)).proper⟩

noncomputable def theory (L : Language) [L.Encodable] [L.LORDefinable]
    (premises : List Nat) (G : OpenTuring.Arithmetic.CodeFunction) : Theory L :=
  OpenTuring.Arithmetic.Craig.Language.paddedTheory L (certificates premises G)

noncomputable instance theory_delta1 (L : Language) [L.Encodable] [L.LORDefinable]
    (premises : List Nat) (G : OpenTuring.Arithmetic.CodeFunction) : (theory L premises G).Δ₁ :=
  OpenTuring.Arithmetic.Craig.Language.paddedTheory_delta1 L (certificates premises G)

section PA
variable [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAStructure V := OpenTuring.Arithmetic.NativePA.arithmeticStructure V
local instance : PAModel V := OpenTuring.Arithmetic.NativePA.model

theorem certificate_iff (premises : List Nat) (G : OpenTuring.Arithmetic.CodeFunction) (source evidence : V) :
    (certificateFormula premises G).val.Evalb ![source,evidence] ↔
      CertC (PAM V) ⟨evidence⟩ ⟨target premises G source⟩ :=
  ((certificate_defined premises G).iff).trans (certified_iff _ _)

theorem prefix_raw (premises : List Nat) (p : PAM V) :
    impPrefix premises p.raw =
      ((premises.map (ofNatA (PAM V))).foldr (cIA (PAM V)) p).raw := by
  induction premises with
  | nil => rfl
  | cons a rest ih => simp only [impPrefix,List.map_cons,List.foldr_cons,raw_cIA,raw_ofNatA,ih]

end PA
end OpenTuring.Calculus.CGB2.Certificates.Theory
