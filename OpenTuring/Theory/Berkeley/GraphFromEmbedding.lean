module
public import OpenTuring.Theory.Berkeley.Movement
public import OpenTuring.SetTheory.Graphs.SelfCodeSyntax

open OpenTuring.Logic.Membership
@[expose] public section

namespace OpenTuring.Theory.Berkeley

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OpenTuring.Logic.FirstOrder OpenTuring.SetTheory
open OpenTuring.SetTheory.Graph (Decoded GraphSentenceMeaning)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "memRel" => (fun x y : V => x ∈ y)

private theorem decoded_output {D G H j : V} (transD : IsTransitive D)
    (records : ∀ p, p ∈ H ↔ ∃ x ∈ G, ∃ y, ⟨x,y⟩ₖ ∈ j ∧ p = {x,{y,D}})
    {a b : V} (aIn : a ∈ D) (bIn : b ∈ D)
    (decode : Decoded memRel G H a b) : OpenTuring.SetTheory.Arithmetic.At memRel j a b := by
  obtain ⟨p,t,hp,ha,ht,hb,outside⟩ := decode
  obtain ⟨x,xG,y,edge,rfl⟩ := (records p).mp hp
  have markerOutside : ({y,D} : V) ∉ D := by
    intro present
    exact mem_irrefl D (transD.transitive _ present _ (by simp))
  have tEq : t = ({y,D} : V) := (show t = x ∨ t = ({y,D} : V) by simpa using ht)
    |>.resolve_left (fun eq => outside (eq.symm ▸ xG))
  have aEq : a = x := (show a = x ∨ a = ({y,D} : V) by simpa using ha)
    |>.resolve_right (fun eq => markerOutside (eq ▸ aIn))
  rw [tEq] at hb
  have bEq : b = y := (show b = y ∨ b = D by simpa using hb)
    |>.resolve_right (fun eq => mem_irrefl D (eq ▸ bIn))
  exact (Arithmetic.at_iff j a b).mpr (aEq.symm ▸ bEq.symm ▸ edge)

private theorem decoded_holds {D G H j : V} (transD : IsTransitive D) (gIn : G ∈ D)
    (records : ∀ p, p ∈ H ↔ ∃ x ∈ G, ∃ y, ⟨x,y⟩ₖ ∈ j ∧ p = {x,{y,D}})
    {x y : V} (inG : x ∈ G) (edge : OpenTuring.SetTheory.Arithmetic.At memRel j x y) :
    Decoded memRel G H x y := by
  have outside : ({y,D} : V) ∉ G := by
    intro hit
    have present := transD.transitive G gIn _ hit
    exact mem_irrefl D (transD.transitive _ present _ (by simp))
  exact ⟨{x,{y,D}},{y,D},(records _).mpr ⟨x,inG,y,(Arithmetic.at_iff j x y).mp edge,rfl⟩,
    by simp,by simp,by simp,outside⟩

private theorem preserves_decoded {w D G j : V} (emb : CodedSelfEmbedding w D j)
    (transD : IsTransitive D) (gIn : G ∈ D) (fixed : OpenTuring.SetTheory.Arithmetic.At memRel j G G)
    (x y : {x : V // x ∈ D}) (input : Decoded memRel G G x.val y.val) :
    Decoded memRel G G (emb.image x).val (emb.image y).val := by
  obtain ⟨p,t,pG,xp,tp,yt,tG⟩ := input
  let g : {z : V // z ∈ D} := ⟨G,gIn⟩
  let a : {z : V // z ∈ D} := ⟨p,transD.transitive G gIn p pG⟩
  let b : {z : V // z ∈ D} := ⟨t,transD.transitive p a.property t tp⟩
  have gFixed := (emb.image_eq_iff g G).mpr fixed
  have pIn := (emb.preserves_mem a g).mp pG
  have noT := (not_congr (emb.preserves_mem b g)).mp tG
  rw [gFixed] at pIn noT
  exact ⟨(emb.image a).val,(emb.image b).val,pIn,
    (emb.preserves_mem x a).mp xp,(emb.preserves_mem b a).mp tp,
    (emb.preserves_mem y b).mp yt,noT⟩

theorem graphSentence_of_movement {w : V} (omega : OpenTuring.SetTheory.Arithmetic.Omega memRel w)
    (movement : HasMovingSet memRel w) : GraphSentenceMeaning memRel := by
  obtain ⟨a,moves⟩ := movement
  refine ⟨a,fun G => ?_⟩
  obtain ⟨D,transD,aIn,gIn,keeps⟩ := parameterEnvelope_pair a G
  obtain ⟨j,maps,elementary,z,za,moved⟩ := moves D transD.transitive aIn
  let emb : CodedSelfEmbedding w D j := ⟨omega,maps,elementary⟩
  have fixed := (keeps emb).2
  let g : {x : V // x ∈ D} := ⟨G,gIn⟩
  have gFixed := (emb.image_eq_iff g G).mpr fixed
  let R (x p : V) : Prop := ∃ y, ⟨x,y⟩ₖ ∈ j ∧ p = {x,{y,D}}
  have described : ℒₛₑₜ-relation R := by unfold R; definability
  have unique (x : V) (hx : x ∈ G) : ∃! p, R x p := by
    obtain ⟨y,read,one⟩ := maps.1.1 x (transD.transitive G gIn x hx)
    refine ⟨{x,{y,D}},⟨y,(Arithmetic.at_iff j x y).mp read,rfl⟩,?_⟩
    rintro p ⟨v,raw,rfl⟩
    rw [one v ((Arithmetic.at_iff j x v).mpr raw)]
  obtain ⟨H,records⟩ := replacement_rel_exists_of_mem_existsUnique G R unique described
  refine ⟨H,?_,z,za,?_⟩
  · intro x xG
    let point : {x : V // x ∈ D} := ⟨x,transD.transitive G gIn x xG⟩
    have imageG := (emb.preserves_mem point g).mp xG
    rw [gFixed] at imageG
    refine ⟨(emb.image point).val,imageG,decoded_holds transD gIn records xG (emb.image_at point),?_⟩
    intro v vG y h edge
    obtain ⟨p,t,pG,xp,tp,yt,tG⟩ := edge
    have pD := transD.transitive G gIn p pG
    have tD := transD.transitive p pD t tp
    have yD := transD.transitive t tD y yt
    let input : {x : V // x ∈ D} := ⟨y,yD⟩
    have read := decoded_output transD records yD (transD.transitive G gIn v vG) h
    have same := (emb.image_eq_iff input v).mpr read
    exact same ▸ preserves_decoded emb transD gIn fixed point input ⟨p,t,pG,xp,tp,yt,tG⟩
  · intro fixedZ
    have zD := transD.transitive a aIn z za
    exact moved (decoded_output transD records zD zD fixedZ)

theorem graphSentence_of_berkeley {env : Nat → V} (holds : eval memRel berkeleyAxiom env) :
    GraphSentenceMeaning memRel := by
  obtain ⟨w,d,cardinal⟩ := eval_berkeleyAxiom.mp holds
  exact graphSentence_of_movement cardinal.1 (cardinal.hasMovingSet)

end OpenTuring.Theory.Berkeley
