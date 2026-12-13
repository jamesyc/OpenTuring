module
public import OpenTuring.Logic.Membership.ScopedFormula

/-! Class-defined elementary graphs between independent membership structures.
Finite assignments allow source and target carriers to be empty. -/
@[expose] public section

namespace OpenTuring.SetTheory.Embeddings

open OpenTuring.Logic.Membership

universe u v w
variable {V : Type u} {W : Type v} {X : Type w}

/-- The graph, source and target predicates are supplied by the representation.
The membership relations and carrier universes may differ. -/
structure ClassGraphEmbedding (E : V → V → Prop) (F : W → W → Prop)
    (domain : V → Prop) (codomain : W → Prop) (graph : V → W → Prop) where
  map : Subtype domain → Subtype codomain
  represents : ∀ x y, graph x y ↔ ∃ h : domain x, (map ⟨x, h⟩).val = y
  elementary : ∀ {n : Nat} (p : ScopedFormula n) (env : Fin n → Subtype domain),
    p.eval (fun x y : Subtype domain => E x.val y.val) env ↔
    p.eval (fun x y : Subtype codomain => F x.val y.val) (map ∘ env)

variable {E : V → V → Prop} {F : W → W → Prop}
variable {domain : V → Prop} {codomain : W → Prop} {graph : V → W → Prop}

/-- Convert total-assignment elementarity on an inhabited source to the
finite-assignment contract. -/
def ClassGraphEmbedding.ofTotalEnvironment
    (map : Subtype domain → Subtype codomain)
    (represents : ∀ x y, graph x y ↔ ∃ h : domain x, (map ⟨x, h⟩).val = y)
    (inhabited : Nonempty (Subtype domain))
    (preserves : ∀ (p : Formula) (n : Nat), Bound p n → ∀ env : Nat → Subtype domain,
      OpenTuring.Logic.Membership.eval (fun x y : Subtype domain => E x.val y.val) p env ↔
      OpenTuring.Logic.Membership.eval (fun x y : Subtype codomain => F x.val y.val) p (map ∘ env)) :
    ClassGraphEmbedding E F domain codomain graph where
  map := map
  represents := represents
  elementary p env := by
    obtain ⟨point⟩ := inhabited
    let total := ScopedFormula.extendEnv env point
    have source := p.eval_extend (fun x y : Subtype domain => E x.val y.val) env point
    have target := p.eval_iff_eval (fun x y : Subtype codomain => F x.val y.val)
      (map ∘ env) (map ∘ total) (fun i => by
        change map (env i) = map (ScopedFormula.extendEnv env point i.val)
        rw [ScopedFormula.extendEnv_at])
    exact source.trans ((preserves p.formula _ p.bound total).trans target.symm)

theorem ClassGraphEmbedding.image_mem (j : ClassGraphEmbedding E F domain codomain graph)
    {x : V} {y : W} (edge : graph x y) : codomain y := by
  obtain ⟨h, rfl⟩ := (j.represents x y).mp edge
  exact (j.map ⟨x, h⟩).property

/-- Equality is a formula, so elementary maps are injective. -/
theorem ClassGraphEmbedding.injective (j : ClassGraphEmbedding E F domain codomain graph) :
    Function.Injective j.map := by
  intro x y same
  have preserved : x = y ↔ j.map x = j.map y := by
    simpa [ScopedFormula.eval, ScopedFormula.eqAt, Formula.evalScoped] using
      j.elementary (ScopedFormula.eqAt (0 : Fin 2) (1 : Fin 2))
        (fun i => if i = 0 then x else y)
  exact preserved.mpr same

/-- Every structure has its elementary identity graph. -/
def ClassGraphEmbedding.identity (E : V → V → Prop) (domain : V → Prop) :
    ClassGraphEmbedding E E domain domain (fun x y => domain x ∧ x = y) where
  map := id
  represents _ _ := ⟨fun ⟨hx, same⟩ => ⟨hx, same⟩, fun ⟨hx, same⟩ => ⟨hx, same⟩⟩
  elementary _ _ := Iff.rfl

@[simp] theorem ClassGraphEmbedding.identity_map (E : V → V → Prop) (domain : V → Prop)
    (x : Subtype domain) : (identity E domain).map x = x := rfl

/-- Elementary maps compose; the resulting graph is relational composition. -/
def ClassGraphEmbedding.comp {H : X → X → Prop} {target : X → Prop} {next : W → X → Prop}
    (k : ClassGraphEmbedding F H codomain target next)
    (j : ClassGraphEmbedding E F domain codomain graph) :
    ClassGraphEmbedding E H domain target (fun x z => ∃ y, graph x y ∧ next y z) where
  map := k.map ∘ j.map
  represents x z := by
    constructor
    · rintro ⟨y, first, second⟩
      obtain ⟨hx, same⟩ := (j.represents x y).mp first
      obtain ⟨hy, image⟩ := (k.represents y z).mp second
      refine ⟨hx, ?_⟩
      have middle : j.map ⟨x, hx⟩ = ⟨y, hy⟩ := Subtype.ext same
      change (k.map (j.map ⟨x, hx⟩)).val = z
      rw [middle]
      exact image
    · rintro ⟨hx, image⟩
      refine ⟨(j.map ⟨x, hx⟩).val, (j.represents _ _).mpr ⟨hx, rfl⟩, ?_⟩
      exact (k.represents _ _).mpr ⟨(j.map ⟨x, hx⟩).property, image⟩
  elementary p env := (j.elementary p env).trans (k.elementary p (j.map ∘ env))

@[simp] theorem ClassGraphEmbedding.comp_map
    {H : X → X → Prop} {target : X → Prop} {next : W → X → Prop}
    (k : ClassGraphEmbedding F H codomain target next)
    (j : ClassGraphEmbedding E F domain codomain graph) (x : Subtype domain) :
    (k.comp j).map x = k.map (j.map x) := rfl

/-- The image of the smaller source lies in the smaller target. -/
def ClassGraphEmbedding.ClosedOn (j : ClassGraphEmbedding E F domain codomain graph)
    (source : V → Prop) (target : W → Prop) : Prop :=
  ∀ x : Subtype domain, source x.val → target (j.map x).val

def ClassGraphEmbedding.restrictMap (j : ClassGraphEmbedding E F domain codomain graph)
    {source : V → Prop} {target : W → Prop} (included : ∀ x, source x → domain x)
    (closed : j.ClosedOn source target) (x : Subtype source) : Subtype target :=
  let point : Subtype domain := ⟨x.val, included x.val x.property⟩
  ⟨(j.map point).val, closed point x.property⟩

theorem ClassGraphEmbedding.restrictMap_spec (j : ClassGraphEmbedding E F domain codomain graph)
    {source : V → Prop} {target : W → Prop} (included : ∀ x, source x → domain x)
    (closed : j.ClosedOn source target) (x : Subtype source) (y : W) :
    graph x.val y ↔ (j.restrictMap included closed x).val = y := by
  rw [j.represents]
  exact ⟨fun ⟨_, same⟩ => same, fun same => ⟨included x.val x.property, same⟩⟩

/-- Equip a closed restriction with its elementarity proof for the smaller carriers.
Closure alone does not imply that either smaller carrier is elementary. -/
def ClassGraphEmbedding.restrict (j : ClassGraphEmbedding E F domain codomain graph)
    {source : V → Prop} {target : W → Prop} (included : ∀ x, source x → domain x)
    (closed : j.ClosedOn source target)
    (preserves : ∀ {n : Nat} (p : ScopedFormula n) (env : Fin n → Subtype source),
      p.eval (fun x y : Subtype source => E x.val y.val) env ↔
      p.eval (fun x y : Subtype target => F x.val y.val) (j.restrictMap included closed ∘ env)) :
    ClassGraphEmbedding E F source target (fun x y => source x ∧ graph x y) where
  map := j.restrictMap included closed
  elementary := preserves
  represents x y :=
    ⟨fun ⟨h, edge⟩ => ⟨h, (j.restrictMap_spec included closed ⟨x, h⟩ y).mp edge⟩,
      fun ⟨h, eq⟩ => ⟨h, (j.restrictMap_spec included closed ⟨x, h⟩ y).mpr eq⟩⟩

end OpenTuring.SetTheory.Embeddings
