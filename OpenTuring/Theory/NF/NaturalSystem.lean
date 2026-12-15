module
public import OpenTuring.Theory.NF.Definability

/-! A typed internal Peano-domain interface. Induction is restricted to
predicates with stratified formulas. The actual pure-NF construction is in
`NF.Naturals`, keeping recursion independent of that construction. -/
@[expose] public section

namespace OpenTuring.Theory.NF
variable {V : Type u} {E : V → V → Prop}

/-- An internal natural-number domain whose successor is homogeneous. -/
structure NaturalSystem (E : V → V → Prop) where
  zero : V
  domain : V
  succ : V → V
  zero_mem : E zero domain
  succ_mem : ∀ n, E n domain → E (succ n) domain
  succ_ne_zero : ∀ n, E n domain → succ n ≠ zero
  succ_injective : ∀ n m, E n domain → E m domain → succ n = succ m → n = m
  succ_defined : Definable E (fun _ : Fin 2 => 0) (fun args => succ (args 0) = args 1)
  induction : ∀ P : V → Prop,
    Definable E (fun _ : Fin 1 => 0) (fun args => P (args 0)) →
    P zero → (∀ n, E n domain → P n → P (succ n)) → ∀ n, E n domain → P n


namespace NaturalSystem
variable (natural : NaturalSystem E)

abbrev Carrier := {n : V // E n natural.domain}

def zeroElement : natural.Carrier := ⟨natural.zero, natural.zero_mem⟩

def succElement (n : natural.Carrier) : natural.Carrier :=
  ⟨natural.succ n.val, natural.succ_mem n.val n.property⟩

end NaturalSystem
end OpenTuring.Theory.NF
