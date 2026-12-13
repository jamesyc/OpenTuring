module
public import OpenTuring.SetTheory.Graphs.FoundationSyntax
public import OpenTuring.FirstOrder.MembershipFragment
public import OpenTuring.SetTheory.Forcing.Rank.Intermediate
public import Mathlib.Tactic.FinCases

public section

open OpenTuring.OmegaInterpretation

open OpenTuring.SetTheory.Graphs (function_value_entry)

open OpenTuring.SetTheory
open OpenTuring.SetTheory.Graphs

namespace OpenTuring.SetTheory.Forcing
open OpenTuring.SetTheory
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open OpenTuring.FirstOrder.MembershipFragment (Formula)
open OpenTuring.SetTheory.Graphs (atDef)
open OpenTuring.SetTheory.Graphs
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P Q op oq π one : V}

noncomputable def quotientName (P π one : V) : V :=
  let row (p : V) := (⟨checkName one p,value π p⟩ₖ : V)
  repl row (by have := checkName_definable (V := V) one; unfold row; definability) P

private def densePartDef : SetTheorySemisentence 3 :=
  “S o D. ∀ s ∈ S, ∃ d ∈ S, d ∈ D ∧ !atDef o d s”

private def densePart : Formula 3 := OpenTuring.FirstOrder.MembershipFragment.lower densePartDef id Empty.elim

private theorem densePart_eval {N : Type} [SetStructure N] [Nonempty N] [N↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (S o D : N) :
    densePart.eval (· ∈ ·) ![S,o,D] ↔ ∀ s ∈ S, ∃ d ∈ S, d ∈ D ∧ Refines o d s := by
  have read : densePart.eval (· ∈ ·) ![S,o,D] ↔ densePartDef.Evalb ![S,o,D] := by
    simpa only [densePart,Semiformula.Evalb.eq_1,Function.comp_id,Empty.eq_elim] using
      OpenTuring.FirstOrder.MembershipFragment.lower_eval (V := N) densePartDef id Empty.elim ![S,o,D]
  exact read.trans (by simp [densePartDef,Refines,Graphs.at_defines.iff])

variable (tQ : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines oq a b → Refines oq b c → Refines oq a c)
variable (rQ : ∀ p ∈ Q, Refines oq p p) (H : GroundGeneric Q (Refines oq))

private theorem quotientName_reads (P π one : V) (z : GenericExtension tQ H rQ) :
    z ∈ (genericNameModel tQ H rQ).val (quotientName P π one) ↔
      ∃ p ∈ P, H.holds (value π p) ∧ z = check tQ H rQ one p := by
  rw [(genericNameModel tQ H rQ).members]
  constructor
  · rintro ⟨u,q,h,hq,eq⟩
    unfold quotientName at h
    obtain ⟨p,hp,same⟩ := (repl_spec _).mp h
    obtain ⟨first,second⟩ := kpair_inj same
    subst u
    subst q
    exact ⟨p,hp,hq,eq.symm⟩
  · rintro ⟨p,hp,hq,rfl⟩
    refine ⟨checkName one p,value π p,?_,hq,rfl⟩
    unfold quotientName
    exact (repl_spec _).mpr ⟨p,hp,rfl⟩

variable (inQ : one ∈ Q) (topQ : ∀ p ∈ Q, Refines oq p one)
variable (tP : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, Refines op a b → Refines op b c → Refines op a c)
variable (rP : ∀ p ∈ P, Refines op p p) (G : GroundGeneric P (Refines op))
variable (pr : π ∈ Q ^ P)
variable (mono : ∀ p ∈ P, ∀ r ∈ P, Refines op r p → Refines oq (value π r) (value π p))
variable (lift : ∀ p ∈ P, ∀ q ∈ Q, Refines oq q (value π p) → ∃ r ∈ P, Refines op r p ∧ Refines oq (value π r) q)
variable (projects : ∀ q, H.holds q ↔ q ∈ Q ∧ ∃ p, G.holds p ∧ Refines oq (value π p) q)

private theorem pred_def (P Q op oq π one D : V) : ℒₛₑₜ-predicate[V] (fun s =>
    ∃ d ∈ P, Refines op s d ∧ ForcesMember Q oq (value π s) (checkName one d) D) := by
  have checkD := checkName_definable (V := V) one
  let slots : Fin 5 → ((Fin 2 → V) → V) := ![fun _ => Q,fun _ => oq,fun v => value π (v 1),fun v => checkName one (v 0),fun _ => D]
  have ds : ∀ i, (ℒₛₑₜ).DefinableFunction (slots i) := by
    intro i
    fin_cases i
    · exact DefinableFunction.const _
    · exact DefinableFunction.const _
    · exact DefinableFunction₂.comp (F := value) (DefinableFunction.const _) (DefinableFunction.projection 1)
    · exact DefinableFunction₁.comp (F := checkName one) (DefinableFunction.projection 0)
    · exact DefinableFunction.const _
  have dm := Definable.substitution (forcesMember_defines (V := V)).to_definable (f := slots) ds
  have guard : (ℒₛₑₜ).Definable (fun v : Fin 2 → V => v 0 ∈ P ∧ Refines op (v 1) (v 0)) := by unfold Refines; definability
  exact Definable.exs (R := fun v d => (d ∈ P ∧ Refines op (v 0) d) ∧ ForcesMember Q oq (value π (v 0)) (checkName one d) D)
    (guard.and dm) |>.of_iff fun v => by simp only [and_assoc]

include pr projects tP rP lift mono in
/-- A dense set of the quotient forcing belongs to the intermediate
model and may be new over the ground. Force its density with the
initial order, then lift a deciding condition into the full order. -/
private theorem meets_quotient [Countable V] (D : V)
    (dense : letI := generic_extension_zf tQ H rQ inQ topQ
      let N := genericNameModel tQ H rQ
      ∀ s ∈ N.val (quotientName P π one), ∃ d ∈ N.val (quotientName P π one), d ∈ N.val D ∧ Refines (check tQ H rQ one op) d s) :
    ∃ d, G.holds d ∧ check tQ H rQ one d ∈ (genericNameModel tQ H rQ).val D := by
  let names : Fin 3 → V := ![quotientName P π one,checkName one op,D]
  have truth (K : GroundGeneric Q (Refines oq)) :
      letI := generic_extension_zf tQ K rQ inQ topQ
      let N := genericNameModel tQ K rQ
      (∀ s ∈ N.val (quotientName P π one), ∃ d ∈ N.val (quotientName P π one), d ∈ N.val D ∧ Refines (check tQ K rQ one op) d s) ↔
        ∃ q, K.holds q ∧ nameLanguage.Forces Q oq q densePart names := by
    letI := generic_extension_zf tQ K rQ inQ topQ
    let N := genericNameModel tQ K rQ
    have e : N.val ∘ names = ![N.val (quotientName P π one),check tQ K rQ one op,N.val D] := by funext i; fin_cases i <;> rfl
    exact (densePart_eval _ _ _).symm.trans (e ▸ N.truth densePart names)
  obtain ⟨q,hq,forces⟩ := (truth H).mp dense
  obtain ⟨_,p,hp,start⟩ := (projects q).mp hq
  have inside (p : V) (hp : p ∈ P) := (mem_of_mem_functions pr (function_value_entry pr hp)).2
  let good (s : V) := ∃ d ∈ P, Refines op s d ∧ ForcesMember Q oq (value π s) (checkName one d) D
  have step (s : V) (hs : s ∈ P) (sp : Refines op s p) : ∃ r ∈ P, Refines op r s ∧ good r := by
    obtain ⟨K,sk⟩ := ground_generic_exists (inside s hs) rQ tQ
    letI := generic_extension_zf tQ K rQ inQ topQ
    let j := checkEmbedding tQ K rQ inQ topQ
    have qq := K.weakens sk (H.condition _ hq)
      (tQ _ (inside s hs) _ (inside p (G.condition _ hp)) _ (H.condition _ hq) (mono _ (G.condition _ hp) _ hs sp) start)
    have hit := (truth K).mpr ⟨q,qq,forces⟩
    obtain ⟨z,hz,zin,below⟩ := hit (j.toEmbedding s) ((quotientName_reads tQ rQ K P π one _).mpr ⟨s,hs,sk,rfl⟩)
    obtain ⟨d,hd,dk,rfl⟩ := (quotientName_reads tQ rQ K P π one z).mp hz
    have ds := (j.edge_iff op d s).mp below
    obtain ⟨b,bk,force⟩ := (quotientMembership_mk tQ K rQ (checkName one d) D).mp zin
    obtain ⟨k,hk,kb,kd⟩ := K.directed bk dk
    obtain ⟨r,hr,rd,rk⟩ := lift d hd k (K.condition _ hk) kd
    have rb := tQ _ (inside r hr) _ (K.condition _ hk) _ (K.condition _ bk) rk kb
    exact ⟨r,hr,tP r hr d hd s hs rd ds,d,hd,rd,force_member_mono tQ (inside r hr) rb force⟩
  have ord : ℒₛₑₜ-relation[V] (Refines op) := by unfold Refines; definability
  obtain ⟨r,gr,⟨d,hd,rd,forced⟩⟩ := G.meets_below ord rP good (pred_def P Q op oq π one D) hp step tP
  have gd := G.weakens gr hd rd
  have hr := inside r (G.condition _ gr)
  have selected := (projects _).mpr ⟨hr,r,gr,rQ _ hr⟩
  exact ⟨d,gd,(quotientMembership_mk tQ H rQ (checkName one d) D).mpr ⟨_,selected,forced⟩⟩

/-- Conditions of the quotient over H are the ground conditions whose
projection belongs to H. The order is inherited from the ground. -/
noncomputable def quotientPoset (P π one : V) : GenericExtension tQ H rQ :=
  (genericNameModel tQ H rQ).val (quotientName P π one)

theorem quotientPoset_eq_value (P π one : V) :
    quotientPoset tQ rQ H P π one = (genericNameModel tQ H rQ).val (quotientName P π one) := by rfl

theorem quotientPoset_reads (P π one : V) (z : GenericExtension tQ H rQ) :
    z ∈ quotientPoset tQ rQ H P π one ↔ ∃ p ∈ P, H.holds (value π p) ∧ z = check tQ H rQ one p :=
  quotientName_reads tQ rQ H P π one z

include rP tP in
theorem quotient_preorder :
    letI := generic_extension_zf tQ H rQ inQ topQ
    let S := quotientPoset tQ rQ H P π one
    let o := check tQ H rQ one op
    (∀ p ∈ S, Refines o p p) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, Refines o a b → Refines o b c → Refines o a c) := by
  letI := generic_extension_zf tQ H rQ inQ topQ
  let j := checkEmbedding tQ H rQ inQ topQ
  constructor
  · intro p hp
    obtain ⟨s,hs,_,rfl⟩ := (quotientPoset_reads tQ rQ H P π one p).mp hp
    exact (j.edge_iff op s s).mpr (rP s hs)
  · intro a ha b hb c hc ab bc
    obtain ⟨x,hx,_,rfl⟩ := (quotientPoset_reads tQ rQ H P π one a).mp ha
    obtain ⟨y,hy,_,rfl⟩ := (quotientPoset_reads tQ rQ H P π one b).mp hb
    obtain ⟨z,hz,_,rfl⟩ := (quotientPoset_reads tQ rQ H P π one c).mp hc
    exact (j.edge_iff op x z).mpr (tP x hx y hy z hz ((j.edge_iff op x y).mp ab) ((j.edge_iff op y z).mp bc))

include inQ topQ rP tP pr projects in
theorem quotient_order {last : V} (inP : last ∈ P) (topP : ∀ p ∈ P, Refines op p last) :
    letI := generic_extension_zf tQ H rQ inQ topQ
    let S := quotientPoset tQ rQ H P π one
    let f := check tQ H rQ one
    (∀ p ∈ S, Refines (f op) p p) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, Refines (f op) a b → Refines (f op) b c → Refines (f op) a c) ∧
      f last ∈ S ∧ ∀ p ∈ S, Refines (f op) p (f last) := by
  letI := generic_extension_zf tQ H rQ inQ topQ
  let j := checkEmbedding tQ H rQ inQ topQ
  have gs : G.holds last := by
    obtain ⟨s,hs⟩ := G.inhabited
    exact G.weakens hs inP (topP s (G.condition _ hs))
  have qq := (mem_of_mem_functions pr (function_value_entry pr inP)).2
  have top := (quotientPoset_reads tQ rQ H P π one _).mpr
    ⟨last,inP,(projects _).mpr ⟨qq,last,gs,rQ _ qq⟩,rfl⟩
  have base := quotient_preorder tQ rQ H inQ topQ tP rP (π := π)
  refine ⟨base.1,base.2,top,?_⟩
  · intro p hp
    obtain ⟨s,hs,_,rfl⟩ := (quotientPoset_reads tQ rQ H P π one p).mp hp
    exact (j.edge_iff op s last).mpr (topP s hs)

include projects pr tP rP mono lift in
theorem quotient_generic [Countable V] :
    letI := generic_extension_zf tQ H rQ inQ topQ
    ∃ J : GroundGeneric (quotientPoset tQ rQ H P π one) (Refines (check tQ H rQ one op)),
      ∀ z, J.holds z ↔ ∃ p, G.holds p ∧ z = check tQ H rQ one p := by
  letI := generic_extension_zf tQ H rQ inQ topQ
  let j := checkEmbedding tQ H rQ inQ topQ
  let S := quotientPoset tQ rQ H P π one
  let holds (z : GenericExtension tQ H rQ) := ∃ p, G.holds p ∧ z = j.toEmbedding p
  have cond {z} (h : holds z) : z ∈ S := by
    obtain ⟨p,hp,rfl⟩ := h
    have pp := G.condition _ hp
    have qq := (mem_of_mem_functions pr (function_value_entry pr pp)).2
    exact (quotientName_reads tQ rQ H P π one _).mpr ⟨p,pp,(projects _).mpr ⟨qq,p,hp,rQ _ qq⟩,rfl⟩
  refine ⟨⟨holds,fun _ => cond,?_,?_,?_,?_⟩,fun _ => Iff.rfl⟩
  · obtain ⟨p,hp⟩ := G.inhabited
    exact ⟨_,p,hp,rfl⟩
  · rintro _ z ⟨p,hp,rfl⟩ hz below
    obtain ⟨q,hq,_,rfl⟩ := (quotientName_reads tQ rQ H P π one z).mp hz
    exact ⟨q,G.weakens hp hq ((j.edge_iff op _ _).mp below),rfl⟩
  · rintro _ _ ⟨p,hp,rfl⟩ ⟨q,hq,rfl⟩
    obtain ⟨r,hr,rp,rq⟩ := G.directed hp hq
    exact ⟨_,⟨r,hr,rfl⟩,(j.edge_iff op r p).mpr rp,(j.edge_iff op r q).mpr rq⟩
  · intro d sub dense
    obtain ⟨D,rfl⟩ := (genericNameModel tQ H rQ).onto d
    obtain ⟨p,hp,hit⟩ := meets_quotient tQ rQ H inQ topQ tP rP G pr mono lift projects D fun s hs => by
      obtain ⟨q,hq,below⟩ := dense s hs
      exact ⟨q,sub q hq,hq,below⟩
    exact ⟨_,hit,p,hp,rfl⟩

end OpenTuring.SetTheory.Forcing
