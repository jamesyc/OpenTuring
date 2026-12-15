module
public import OpenTuring.SetTheory.Classes.RecurrenceCapabilities
public import OpenTuring.SetTheory.Order.OrderTypeReflection

/-! Class selection from represented predecessor segments. Unlike a pure
set-language global-order interface, this interface supports minima for
formulas with any finitely many represented class parameters. Its segments
carry actual internal order-isomorphism graphs, rather than an external
well-foundedness assumption. -/
@[expose] public section
namespace OpenTuring.SquareRepresentation.SquareContext
open OpenTuring.Calculus.RelationEquations
open OpenTuring.SetTheory.Membership
variable {A : Type u} {V : Type v} {M : Algebra A} (N : SquareContext M V)

structure ClassWellOrder (host before : A) : Prop where
  irrefl : ∀x, N.square.rel host x x → ¬N.square.rel before x x
  trans : ∀x y z, N.square.rel host x x → N.square.rel host y y → N.square.rel host z z →
    N.square.rel before x y → N.square.rel before y z → N.square.rel before x z
  compare : ∀x y, N.square.rel host x x → N.square.rel host y y →
    N.square.rel before x y ∨ x = y ∨ N.square.rel before y x
  segments : ∀x, N.square.rel host x x → ∃segment height,
    (∀y, N.mem y segment ↔ N.square.rel host y y ∧ N.square.rel before y x) ∧
      N.OrderType (N.square.rel before) segment height

def LeastClassValue (host before relation : A) (anchor value : V) : Prop :=
  N.square.rel host value value ∧ N.square.rel relation anchor value ∧
    ∀earlier, N.square.rel host earlier earlier → N.square.rel before earlier value →
      ¬N.square.rel relation anchor earlier

theorem leastClassValue_def (host before relation : A) {d i j : Nat} (hi : i < d) (hj : j < d) :
    N.square.Definable d (fun env => N.LeastClassValue host before relation (env i) (env j)) :=
  (Definable.atom (S := N.square) host hj hj).and
    ((Definable.atom (S := N.square) relation hi hj).and
      (Definable.all ((Definable.atom (S := N.square) host (n := d+1) (i := 0) (j := 0)
        (by omega) (by omega)).implies
          ((Definable.atom (S := N.square) before (n := d+1) (i := 0) (j := j+1)
            (by omega) (by omega)).implies
              (Definable.atom (S := N.square) relation (n := d+1) (i := i+1) (j := 0)
                (by omega) (by omega)).not))))

theorem leastClassValue_exists {host before relation : A} (order : N.ClassWellOrder host before)
    (anchor : V) (inhabited : ∃value, N.square.rel host value value ∧ N.square.rel relation anchor value) :
    ∃value, N.LeastClassValue host before relation anchor value := by
  obtain ⟨candidate,inHost,property⟩ := inhabited
  obtain ⟨segment,height,members,graph,witness⟩ := order.segments candidate inHost
  have ordered := witness.wellOrder N (fun x y hx hy => order.compare x y
    ((members x).mp hx).1 ((members y).mp hy).1)
  obtain ⟨candidates,reading⟩ := N.separate []
    (Definable.atom (S := N.square) relation (n := 2) (i := 1) (j := 0)
      (by decide) (by decide)) segment anchor
  by_cases populated : ∃x, N.mem x candidates
  · obtain ⟨least,inside,minimal⟩ := ordered.least candidates
      (fun x member => ((reading x).mp member).1) populated
    have leastMember := ((reading least).mp inside).1
    have leastHost := ((members least).mp leastMember).1
    refine ⟨least,leastHost,((reading least).mp inside).2,?_⟩
    intro earlier earlierHost beforeLeast earlierProperty
    have earlierSegment := (members earlier).mpr ⟨earlierHost,order.trans earlier least candidate
      earlierHost leastHost inHost beforeLeast ((members least).mp leastMember).2⟩
    rcases minimal earlier ((reading earlier).mpr ⟨earlierSegment,earlierProperty⟩) with same | afterLeast
    · exact order.irrefl least leastHost (same.symm ▸ beforeLeast)
    · exact order.irrefl least leastHost (order.trans least earlier least leastHost earlierHost leastHost
        afterLeast beforeLeast)
  · refine ⟨candidate,inHost,property,?_⟩
    intro earlier earlierHost beforeCandidate earlierProperty
    exact populated ⟨earlier,(reading earlier).mpr
      ⟨(members earlier).mpr ⟨earlierHost,beforeCandidate⟩,earlierProperty⟩⟩

theorem leastClassValue_unique {host before relation : A} (order : N.ClassWellOrder host before)
    {anchor first second : V} (left : N.LeastClassValue host before relation anchor first)
    (right : N.LeastClassValue host before relation anchor second) : first = second := by
  rcases order.compare first second left.1 right.1 with before | same | after
  · exact (right.2.2 first left.1 before left.2.1).elim
  · exact same
  · exact (left.2.2 second right.1 after right.2.1).elim

theorem leastClassSelection (closed : N.ClassComprehension) (host before relation : A) :
    ∃selection, ∀anchor value, N.square.rel selection anchor value ↔
      N.LeastClassValue host before relation anchor value :=
  closed.binary (N.leastClassValue_def host before relation (d := 2) (i := 0) (j := 1)
    (by decide) (by decide))

end OpenTuring.SquareRepresentation.SquareContext
