module
public import Init

@[expose] public section

/-! The same set serves two roles. A seed carries one edge as a token and
none as a position. An unordered pair of generated objects has the opposite
behavior: it is inert as a token and can contain at most two seed edges. -/
namespace OpenTuring.SetTheory.Graphs

structure TokenStage (U : Type u) where
  mem : U → U → Prop
  domain : U
  transitive : ∀ {x y}, mem x y → mem y domain → mem x domain
  external : ¬ mem domain domain
  pair : U → U → U
  mem_pair : ∀ {z x y}, mem z (pair x y) ↔ z = x ∨ z = y

namespace TokenStage
variable {U : Type u} (S : TokenStage U)
abbrev Elem := {x : U // S.mem x S.domain}
def marker := S.pair S.domain S.domain
def tag (y : S.Elem) := S.pair S.marker y.val
def edge (x y : S.Elem) := S.pair x.val (S.tag y)

def token (p : U) (x y : S.Elem) :=
  S.mem x.val p ∧ ∃ t, S.mem t p ∧ ¬ S.mem t S.domain ∧ S.mem y.val t
def position (p : U) (x y : S.Elem) := ∃ t, S.mem t p ∧ S.token t x y

private theorem out {a b} (aout : ¬ S.mem a S.domain) : ¬ S.mem (S.pair a b) S.domain :=
  fun h => aout (S.transitive (S.mem_pair.mpr (Or.inl rfl)) h)

private theorem tag_out (y : S.Elem) : ¬ S.mem (S.tag y) S.domain :=
  S.out (S.out S.external)

theorem edge_token (x y a b : S.Elem) : S.token (S.edge x y) a b ↔ a = x ∧ b = y := by
  constructor
  · rintro ⟨ha, t, ht, outside, hb⟩
    have ax : a.val = x.val :=
      (S.mem_pair.mp ha).resolve_right (fun e => S.tag_out y (e ▸ a.property))
    have tt := (S.mem_pair.mp ht).resolve_left (fun e => outside (e ▸ x.property))
    rw [tt] at hb
    have by' := (S.mem_pair.mp hb).resolve_left
      (fun e => S.out S.external (e ▸ b.property))
    exact ⟨Subtype.ext ax, Subtype.ext by'⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨S.mem_pair.mpr (Or.inl rfl), _, S.mem_pair.mpr (Or.inr rfl),
      S.tag_out _, S.mem_pair.mpr (Or.inr rfl)⟩

theorem edge_inert (x y a b : S.Elem) : ¬ S.position (S.edge x y) a b := by
  rintro ⟨p, hp, _, t, ht, nt, hb⟩
  rcases S.mem_pair.mp hp with e | e <;> subst p
  · exact nt (S.transitive ht x.property)
  · rcases S.mem_pair.mp ht with e | e <;> subst t
    · have bad := (S.mem_pair.mp hb).elim id id
      exact S.external ((congrArg (fun u => S.mem u S.domain) bad).mp b.property)
    · exact nt y.property

inductive Generated (j : S.Elem → S.Elem) : U → Prop where
  | seed (x : S.Elem) : Generated j (S.edge x (j x))
  | join {p q} : Generated j p → Generated j q → Generated j (S.pair p q)

variable {S} {j : S.Elem → S.Elem}

theorem Generated.outside {p} (hp : S.Generated j p) : ¬ S.mem p S.domain := by
  induction hp with
  | seed x =>
    intro h
    exact S.tag_out _ (S.transitive (S.mem_pair.mpr (Or.inr rfl)) h)
  | join _ _ ih _ => exact S.out ih

/-- The option records the sole possible source of the token's edge. -/
theorem Generated.asToken {p} (hp : S.Generated j p) :
    ∃ a : Option S.Elem, ∀ x y, S.token p x y ↔ a = some x ∧ y = j x := by
  cases hp with
  | seed a =>
    refine ⟨some a, fun x y => ?_⟩
    rw [S.edge_token]
    simp only [Option.some.injEq]
    exact ⟨fun ⟨e, f⟩ => ⟨e.symm, e ▸ f⟩, fun ⟨e, f⟩ => ⟨e.symm, e ▸ f⟩⟩
  | join hp hq =>
    refine ⟨none, fun x _ => ⟨?_, fun h => nomatch h.1⟩⟩
    intro h
    rcases S.mem_pair.mp h.1 with e | e
    · exact False.elim (hp.outside (e ▸ x.property))
    · exact False.elim (hq.outside (e ▸ x.property))

theorem Generated.asPosition {p} (hp : S.Generated j p) :
    ∃ a b : Option S.Elem, ∀ x y, S.position p x y ↔
      (a = some x ∨ b = some x) ∧ y = j x := by
  cases hp with
  | seed a =>
    refine ⟨none, none, fun x y => ?_⟩
    simp [S.edge_inert]
  | join hp hq =>
    obtain ⟨a, ha⟩ := hp.asToken
    obtain ⟨b, hb⟩ := hq.asToken
    refine ⟨a, b, fun x y => ?_⟩
    simp only [position, S.mem_pair, exists_or, or_and_right]
    simp [ha, hb]

theorem generated_graph (S : TokenStage U) (j : S.Elem → S.Elem) (x y) :
    (∃ p, S.Generated j p ∧ S.token p x y) ↔ y = j x := by
  constructor
  · rintro ⟨p, hp, xy⟩
    obtain ⟨_, h⟩ := hp.asToken
    exact ((h x y).mp xy).2
  · rintro rfl
    exact ⟨_, .seed x, (S.edge_token ..).mpr ⟨rfl, rfl⟩⟩

theorem generated_directed {p q} (hp : S.Generated j p) (hq : S.Generated j q) :
    ∃ r, S.Generated j r ∧ S.mem p r ∧ S.mem q r :=
  ⟨_, .join hp hq, S.mem_pair.mpr (Or.inl rfl), S.mem_pair.mpr (Or.inr rfl)⟩

end TokenStage
end OpenTuring.SetTheory.Graphs
