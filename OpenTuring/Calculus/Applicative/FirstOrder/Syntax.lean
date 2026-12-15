module
public import OpenTuring.Calculus.Applicative.FirstOrder.Language

/-! Literal finite universal theories. The core contains the ordinary
applicative laws and splitting. The readback extension consists of three
additional equations and is kept as a separate axiom list. -/
@[expose] public section
namespace OpenTuring.Calculus.Applicative.FirstOrder
open FFL FFL.FirstOrder

inductive CoreClause where
  | reflexive | symmetric | transitive | application
  | constant | substitution | diagonal | lens | separated | split
  deriving DecidableEq, Repr

inductive ReadbackClause where
  | header | retrieval | diagonal
  deriving DecidableEq, Repr

abbrev Clause := CoreClause ⊕ ReadbackClause

def coreClauses : List CoreClause :=
  [.reflexive,.symmetric,.transitive,.application,.constant,.substitution,.diagonal,.lens,.separated,.split]
def readbackClauses : List ReadbackClause := [.header,.retrieval,.diagonal]
def clauses : List Clause := coreClauses.map Sum.inl ++ readbackClauses.map Sum.inr

theorem coreClauses_complete (clause : CoreClause) : clause ∈ coreClauses := by cases clause <;> decide
theorem readbackClauses_complete (clause : ReadbackClause) : clause ∈ readbackClauses := by cases clause <;> decide
theorem clauses_complete (clause : Clause) : clause ∈ clauses := by
  cases clause with
  | inl clause => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨clause,coreClauses_complete clause,rfl⟩))
  | inr clause => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨clause,readbackClauses_complete clause,rfl⟩))

namespace Syntax
abbrev Term := Semiterm language Empty 4
abbrev Body := Semisentence language 4
def x : Term := .bvar 0
def y : Term := .bvar 1
def z : Term := .bvar 2
def w : Term := .bvar 3

def coreBody : CoreClause → Body
  | .reflexive => related x x
  | .symmetric => related x y 🡒 related y x
  | .transitive => (related x y ⋏ related y z) 🡒 related x z
  | .application => (related x y ⋏ related z w) 🡒 related (app x z) (app y w)
  | .constant => related (app (constant x) y) x
  | .substitution => related (app (app (app substitution y) z) x)
      (app (app y (constant x)) (app z x))
  | .diagonal => related (app (test x x) y) y
  | .lens => related (app (look x y) (app z x)) (app (test x y) (app z y))
  | .separated => ∼related eye (constant eye)
  | .split => related x y ⋎ related (app (test x y) z) (app (test x y) w)

def initial (f u : Term) : Term := app f (app u base)
def read (f v : Term) : Term := app f (header v)
def project (f v : Term) : Term := app f (app (app v f) base)
def sample (f u : Term) : Term := read f (project f (read f (initial f u)))

def readbackBody : ReadbackClause → Body
  | .header => related (app (header x) y) (test y x)
  | .retrieval => related (app base (header x)) (constant x)
  | .diagonal =>
      let u := argument x x
      related (app (test (sample x u) (initial x u)) (app x y)) (app u (header y))

def body : Clause → Body
  | .inl c => coreBody c
  | .inr c => readbackBody c

def sentence (clause : Clause) : Sentence language := ∀¹* body clause
def coreSentences : List (Sentence language) := coreClauses.map (fun c => sentence (.inl c))
def sentences : List (Sentence language) := clauses.map sentence

theorem body_open (clause : Clause) : (body clause).Open := by
  cases clause with
  | inl clause => cases clause <;> simp [body,coreBody,related]
  | inr clause => cases clause <;> simp [body,readbackBody,related]

end Syntax

def coreTheory : Theory language := {p | p ∈ Syntax.coreSentences}
def readbackTheory : Theory language := {p | p ∈ Syntax.sentences}

end OpenTuring.Calculus.Applicative.FirstOrder
