module
public import I3_276.Calculus.Relabel
public import OpenTuring.Arithmetic.CodedVector
public import OpenTuring.Calculus.GuardedEquations.Search.Model.CodedRewrite

open OpenTuring.Arithmetic.CodedVector (appendVector)
@[expose] public section

open OpenTuring

namespace I3_276.ModelRelabel

open OpenTuring.Calculus.RelationEquations OpenTuring.Equational.SearchProgram
open OpenTuring.Arithmetic.Machine.SourceWords
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def tag (a k : M) : M := by
  classical
  exact if a = 0 then (if k = 5 then 4 else if k = 4 then 5 else k)
    else if a = 1 then (if k = 1 then 0 else if k = 0 then 1 else k) else k

def tagDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma “out a k.
  (a = 0 ∧ ((k = 5 ∧ out = 4) ∨ (k = 4 ∧ out = 5) ∨ (k ≠ 5 ∧ k ≠ 4 ∧ out = k))) ∨
  (a = 1 ∧ ((k = 1 ∧ out = 0) ∨ (k = 0 ∧ out = 1) ∨ (k ≠ 1 ∧ k ≠ 0 ∧ out = k))) ∨
  (a ≠ 0 ∧ a ≠ 1 ∧ out = k)”

theorem tagDef_eval (out a k : M) : tagDef.val.Evalb ![out,a,k] ↔ out = tag a k := by
  classical
  by_cases a0 : a = 0 <;> by_cases a1 : a = 1 <;> by_cases k0 : k = 0 <;>
    by_cases k1 : k = 1 <;> by_cases k4 : k = 4 <;> by_cases k5 : k = 5 <;>
    simp_all [tagDef,tag,numeral_eq_natCast]

theorem tag_cast (a k : Nat) : tag (a : M) (k : M) = (Calculus.tag a k : M) := by
  have n5 : ((k : M) = 5) ↔ k = 5 := by exact_mod_cast (Iff.rfl : k = 5 ↔ k = 5)
  have n4 : ((k : M) = 4) ↔ k = 4 := by exact_mod_cast (Iff.rfl : k = 4 ↔ k = 4)
  simp [tag,Calculus.tag,n5,n4]

@[simp] theorem tag_involution (a k : M) : tag a (tag a k) = k := by
  classical
  unfold tag
  split <;> split <;> simp_all <;> repeat' split <;> simp_all

noncomputable def token (v : M) : M := ⟪π₁ v,tag (π₁ v) (π₂ v)⟫

def tokenGraph : 𝚺ᴬ₁.Semisentence 2 :=
  .mkSigma “out head. ∃ a k l, !pairDef head a k ∧ !tagDef l a k ∧ !pairDef out a l”

theorem token_defined : 𝚺ᴬ₁.DefinedFunction₁ (token (M := M)) tokenGraph := .mk fun v => by
  simp [tokenGraph, tagDef_eval, pair_defined.iff]
  constructor
  · rintro ⟨a,k,h,hout⟩
    simpa [h,token] using hout
  · intro h
    exact ⟨π₁ (v 1),π₂ (v 1),(pair_unpair _).symm,h⟩

noncomputable abbrev word := OpenTuring.Arithmetic.CodedVector.map (token_defined (M := M))

@[simp] theorem word_zero : word (0 : M) = 0 := OpenTuring.Arithmetic.CodedVector.map_zero _
@[simp] theorem word_cons (x xs : M) : word (x ∷ xs) = token x ∷ word xs :=
  OpenTuring.Arithmetic.CodedVector.map_cons _ x xs
@[definability] instance word_definable : 𝚺ᴬ₁-Function₁ (word (M := M)) :=
  OpenTuring.Arithmetic.CodedVector.map_definable _

theorem word_append (a b : M) : word (appendVector a b) = appendVector (word a) (word b) :=
  OpenTuring.Arithmetic.CodedVector.map_append _ a b

theorem word_length (a : M) : len (word a) = len a :=
  OpenTuring.Arithmetic.CodedVector.map_length _ a

theorem word_involution (a : M) : word (word a) = a :=
  OpenTuring.Arithmetic.CodedVector.map_involutive _ (fun x => by simp [token,pair_unpair]) a

private theorem tag_guard (a k : M) : (3 : M) ≤ tag a k ↔ (3 : M) ≤ k := by
  classical
  have h1 : ¬ (3 : M) ≤ 1 := by exact_mod_cast (by decide : ¬ (3 : Nat) ≤ 1)
  have h0 : ¬ (3 : M) ≤ 0 := by exact_mod_cast (by decide : ¬ (3 : Nat) ≤ 0)
  have h4 : (3 : M) ≤ 4 := by exact_mod_cast (by decide : (3 : Nat) ≤ 4)
  have h5 : (3 : M) ≤ 5 := by exact_mod_cast (by decide : (3 : Nat) ≤ 5)
  unfold tag
  split_ifs <;> simp_all

private theorem guardedMap {d : M} (allowed : d=0 ∨ d=3) {x y : M}
    (h : guardedStep d x y) :
    guardedStep d ⟪word (π₁ x), π₂ x⟫ ⟪word (π₁ y), π₂ y⟫ := by
  obtain ⟨t,ts,hp,ht,hs,rfl⟩ := h
  refine ⟨token t,word ts,by simpa using hp,by simp [ht],?_,by simp [token]⟩
  simp only [token,Arithmetic.pi₂_pair]
  rcases allowed with rfl | rfl
  · exact Arithmetic.zero_le _
  · exact (tag_guard _ _).mpr hs

theorem closed_map {d x : M} (allowed : d=0 ∨ d=3) (hx : ClosedVector d x) :
    ClosedVector d (word x) := by
  let change := fun v : M => ⟪word (π₁ v),π₂ v⟫
  have defn : 𝚺ᴬ₁-Function₁ change := by unfold change; definability
  have h := OpenTuring.Arithmetic.InternalTrace.Chain.map hx change defn (fun _ _ edge => guardedMap allowed edge)
  simpa only [ClosedVector,GuardedConsumes,word_length,change,Arithmetic.pi₁_pair,Arithmetic.pi₂_pair,word_zero] using h

private theorem word_join (xs : List M) :
    word (joinVectors xs) = joinVectors (xs.map word) := by
  induction xs with
  | nil => simp [joinVectors]
  | cons t xs ih => simp [joinVectors,word_append,ih]

theorem word_app (k : Nat) (ts : List M) :
    word (modelApplication (k : M) ts) =
      modelApplication ((Calculus.tag ts.length k : Nat) : M) (ts.map word) := by
  simp [modelApplication,token,word_join,tag_cast]

noncomputable def mappedValues (v : M) : M := ?[word v.[0],word v.[1],word v.[2],word v.[3]]

theorem mapped_get (v : M) (i : Fin 4) :
    (mappedValues v).[(i.val : M)] = word v.[(i.val : M)] := by
  have three : (3 : M) = 2+1 := by exact_mod_cast (show (3 : Nat) = 2+1 by decide)
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl <;> simp [mappedValues,three,nth_adjoin_succ]

theorem word_template (v : M) (p : OpenTuring.Calculus.RelationEquations.Guarded.Templates.Pattern) :
    word (modelTemplate v p) = modelTemplate (mappedValues v) (Calculus.pattern p) := by
  induction p with
  | capture i => simp [modelTemplate,Calculus.pattern, OpenTuring.Calculus.RelationEquations.Guarded.Relabel.pattern,mapped_get]
  | constant k => simp [modelTemplate,Calculus.pattern, OpenTuring.Calculus.RelationEquations.Guarded.Relabel.pattern,word_app]
  | unary k p ih => simp [Calculus.pattern, OpenTuring.Calculus.RelationEquations.Guarded.Relabel.pattern,modelTemplate,word_app,ih]
  | binary k p q ihp ihq => simp [Calculus.pattern, OpenTuring.Calculus.RelationEquations.Guarded.Relabel.pattern,modelTemplate,word_app,ihp,ihq]

end I3_276.ModelRelabel
