module
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Data.Fintype.OfMap
@[expose] public section

namespace OpenTuring.FirstOrder


/-- An ordered list gives its symbols their existing zero-based numeric codes. -/
@[instance_reducible]
def listCoding {X : Type*} [DecidableEq X] (symbols : List X) (covers : ∀ x, x ∈ symbols) :
    Encodable X where
  encode x := symbols.idxOf x
  decode n := symbols[n]?
  encodek x := List.getElem?_idxOf (covers x)

theorem listCoding_range {X : Type*} [DecidableEq X] (symbols : List X) (distinct : symbols.Nodup)
    (covers : ∀ x, x ∈ symbols) (n : Nat) :
    (∃ x, (listCoding symbols covers).encode x = n) ↔ n < symbols.length := by
  constructor
  · rintro ⟨x,rfl⟩
    exact List.idxOf_lt_length_of_mem (covers x)
  · intro hn
    exact ⟨symbols[n], distinct.idxOf_getElem n hn⟩

/-- Decoding an index and encoding the optional result only checks the length of
the table. This keeps effective coding independent of the symbols themselves. -/
theorem listCoding_roundtrip {X : Type*} [DecidableEq X] (symbols : List X)
    (distinct : symbols.Nodup) (covers : ∀ x, x ∈ symbols) (n : Nat) :
    letI : Encodable X := listCoding symbols covers
    Encodable.encode (Encodable.decode n : Option X) =
      if n < symbols.length then n + 1 else 0 := by
  let : Encodable X := listCoding symbols covers
  change Encodable.encode (symbols[n]?) = _
  by_cases hn : n < symbols.length
  · rw [ite_eq_left hn, List.getElem?_eq_getElem hn, Encodable.encode_some]
    change symbols.idxOf symbols[n] + 1 = n + 1
    rw [distinct.idxOf_getElem n hn]
  · rw [ite_eq_right hn, List.getElem?_eq_none (Nat.le_of_not_gt hn), Encodable.encode_none]

/-- A finite list of symbols at each arity, independent of any arithmetic representation. -/
structure FiniteSymbolTable (Symbol : Nat → Type u) where
  symbols : (arity : Nat) → List (Symbol arity)
  complete : ∀ {arity} (symbol : Symbol arity), symbol ∈ symbols arity
  distinct : ∀ arity, (symbols arity).Nodup

@[instance_reducible]
def FiniteSymbolTable.encoding {Symbol : Nat → Type u} [∀ k, DecidableEq (Symbol k)]
    (table : FiniteSymbolTable Symbol) (arity : Nat) : Encodable (Symbol arity) :=
  listCoding (table.symbols arity) table.complete

/-- Enumerate all symbols when the caller supplies a bound on their arities. -/
@[instance_reducible]
def FiniteSymbolTable.fintype {Symbol : Nat → Type u} [DecidableEq (Σ k, Symbol k)]
    (table : FiniteSymbolTable Symbol) (bound : Nat)
    (bounded : ∀ {k} (_ : Symbol k), k < bound) : Fintype (Σ k, Symbol k) :=
  Fintype.ofList ((List.range bound).flatMap fun k => (table.symbols k).map (Sigma.mk k)) (by
    rintro ⟨k,symbol⟩
    exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (bounded symbol),
      List.mem_map.mpr ⟨symbol,table.complete symbol,rfl⟩⟩)

end OpenTuring.FirstOrder
