module
public import OpenTuring.FirstOrder.DirectTranslation.Reading

/-! Compose exact model readings through the existing direct-translation
templates. The intermediate model may be a separately constructed carrier;
it need not be the translation's canonical subtype. -/
@[expose] public section
namespace OpenTuring.FirstOrder.DirectTranslation
open FFL FFL.FirstOrder

variable {H G K : Language} [H.Eq] [G.Eq] [K.Eq]
variable {T : Theory H} [𝗘𝗤 H ⪯ T] {U : Theory G} [𝗘𝗤 G ⪯ U]
variable (outer : DirectTranslation T G) (inner : DirectTranslation U K)
variable {M N P : Type*}
variable [Tarski.Structure H M] [Nonempty M] [Tarski.Structure.Eq H M] [M↓[H] ⊧* T]
variable [Tarski.Structure G N] [Tarski.Structure K P]

def composeReading (first : outer.toTemplates.ModelReading M N)
    (second : inner.toTemplates.ModelReading N P) :
    (outer.toTemplates.comp inner.toTemplates).ModelReading M P where
  embed := ⟨fun x => first.embed (second.embed x),
    fun _ _ same => second.embed.injective (first.embed.injective same)⟩
  domain x := by
    rw [DirectTemplates.comp, Semiformula.val_operator_and]
    have reading (y : N) :
        (outer.translate inner.domain.sentence).Evalb ![first.embed y] ↔
          inner.domain.val ![y] := by
      simpa only [Matrix.comp₁, Semiformula.Operator.val] using
        outer.evalb_of_reading first inner.domain.sentence ![y]
    constructor
    · rintro ⟨inHost, inGuest⟩
      obtain ⟨y,rfl⟩ := (first.domain x).mp inHost
      obtain ⟨z,same⟩ := (second.domain y).mp ((reading y).mp inGuest)
      exact ⟨z,congrArg first.embed same⟩
    · rintro ⟨z,rfl⟩
      exact ⟨first.domainAt (second.embed z),
        (reading (second.embed z)).mpr (second.domainAt z)⟩
  relation symbol values := by
    change (outer.translate (inner.rel symbol).sentence).Evalb
      (first.embed ∘ second.embed ∘ values) ↔ Tarski.Structure.rel symbol values
    have reading := (outer.evalb_of_reading first (inner.rel symbol).sentence
      (second.embed ∘ values)).trans (second.relation symbol values)
    exact reading
  function symbol values result := by
    change (outer.translate (inner.func symbol).sentence).Evalb
      (first.embed (second.embed result) :> first.embed ∘ second.embed ∘ values) ↔
        result = Tarski.Structure.func symbol values
    have reading := (outer.evalb_of_reading first (inner.func symbol).sentence
      (second.embed result :> second.embed ∘ values)).trans
        (second.function symbol values result)
    simpa only [Matrix.comp_vecCons''] using reading

end OpenTuring.FirstOrder.DirectTranslation
