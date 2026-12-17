module

public import Parafree.HmlRibbonBlock
public import Parafree.HmlFConsequences
public import Parafree.HmlTheoremB
import Lean.Elab.Tactic.Omega

/-!
# The ribbon groups of §9.5

The indexing type of the blocks and both endpoint maps are arbitrary.
The corank statement only needs that every unordered pair is represented.
-/

@[expose] public section
noncomputable section

namespace Parafree.Pro.Homology.Revised.Ribbon

open RibbonBlock Orr

variable {G H : Type} [Group G] [Group H]

theorem block {x y u : G} [IsFreeGroup G]
    (hr : u = (y*u*x*y⁻¹)*x*(y*u*x*y⁻¹)⁻¹) :
    Commute x y ∧ u = x := by
  let K := Subgroup.closure ({x,y,u} : Set G)
  let a : K := ⟨x,Subgroup.subset_closure (by simp)⟩
  let b : K := ⟨y,Subgroup.subset_closure (by simp)⟩
  let c : K := ⟨u,Subgroup.subset_closure (by simp)⟩
  have hs : Subgroup.closure {a,b,c} = ⊤ := by
    apply top_unique
    intro z _
    have he : (Subgroup.closure {a,b,c}).map K.subtype = K := by
      rw [MonoidHom.map_closure,Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton]
      rfl
    obtain ⟨t,ht,he'⟩ := (show z.val ∈ (Subgroup.closure {a,b,c}).map K.subtype by
      rw [he]; exact z.property)
    exact (show t = z from Subtype.ext he') ▸ ht
  have h := lemma93 hs (Subtype.ext hr) K.subtype
  rw [Subgroup.range_subtype] at h
  obtain ⟨g,hg⟩ := (IsCyclic.exists_generator (α := K))
  have hc (p q : K) : Commute p q := by
    obtain ⟨i,hi⟩ := Subgroup.mem_zpowers_iff.mp (hg p)
    obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp (hg q)
    rw [← hi,← hj]
    exact (Commute.refl _).zpow_zpow _ _
  have hxy : Commute x y := congrArg Subtype.val (hc a b).eq
  have hw : Commute (y*u*x*y⁻¹) x :=
    congrArg Subtype.val (hc (b*c*a*b⁻¹) a).eq
  exact ⟨hxy,hr.trans (by rw [hw.eq,mul_inv_cancel_right])⟩

def twist (x y u : G) : G := (y*u*x*y⁻¹)*x*(y*u*x*y⁻¹)⁻¹

theorem map_twist (p : G →* H) (x y u : G) :
    p (twist x y u) = twist (p x) (p y) (p u) := by
  simp only [twist,map_mul,map_inv]

theorem twist_central (x y u z : G) (h : z ∈ Subgroup.center G) :
    twist x y (z*u) = twist x y u := by
  have he : y*(z*u)*x*y⁻¹ = z*(y*u*x*y⁻¹) := by
    rw [← mul_assoc,Subgroup.mem_center_iff.mp h y]
    simp only [mul_assoc]
  unfold twist
  rw [he,mul_inv_rev,← mul_assoc,mul_assoc z,mul_assoc z,
    ← Subgroup.mem_center_iff.mp h, mul_inv_cancel_right]

theorem twist_fixed (p : G →* H) (hc : p.ker ≤ Subgroup.center G)
    (x y u : G) (h : p (twist x y u) = p u) :
    twist x y u = twist x y (twist x y u) := by
  have hz : twist x y u * u⁻¹ ∈ p.ker := by rw [MonoidHom.mem_ker,map_mul,map_inv,h,mul_inv_cancel]
  have he := twist_central x y u _ (hc hz)
  rwa [inv_mul_cancel_right,eq_comm] at he

variable {α β : Type} (i j : β → α)

def rel (e : β) : FreeGroup (α ⊕ β) :=
  let var := FreeGroup.of (Sum.inr e)
  var * (twist (FreeGroup.of (Sum.inl (i e))) (FreeGroup.of (Sum.inl (j e))) var)⁻¹

abbrev Model := PresentedGroup (Set.range (rel i j))
abbrev x (k : α) : Model i j := PresentedGroup.of (Sum.inl k)
abbrev u (e : β) : Model i j := PresentedGroup.of (Sum.inr e)
abbrev μ : FreeGroup α →* Model i j := FreeGroup.lift (x i j)

theorem relation (e : β) :
    u i j e = twist (x i j (i e)) (x i j (j e)) (u i j e) := by
  have h := PresentedGroup.one_of_mem (rels := Set.range (rel i j)) (Set.mem_range_self e)
  unfold rel at h
  dsimp only at h
  rw [map_mul,map_inv,map_twist,mul_inv_eq_one] at h
  exact h

theorem realize (a : α → G) (b : β → G) (h : ∀ e, b e = twist (a (i e)) (a (j e)) (b e)) :
    ∃ f : Model i j →* G, (∀ k, f (x i j k) = a k) ∧ ∀ e, f (u i j e) = b e := by
  have he : ∀ z ∈ Set.range (rel i j), FreeGroup.lift (Sum.elim a b) z = 1 := by
    rintro z ⟨e,rfl⟩
    simp only [rel,map_mul,map_inv,map_twist,FreeGroup.lift_apply_of,Sum.elim_inl,Sum.elim_inr,
      mul_inv_eq_one]
    exact h e
  exact ⟨PresentedGroup.toGroup he,fun _ => PresentedGroup.toGroup.of he,
    fun _ => PresentedGroup.toGroup.of he⟩


theorem lifted {p : G →* H} (hp : Function.Surjective p) (hc : p.ker ≤ Subgroup.center G)
    (f : Model i j →* H) (a : α → G) (ha : ∀ k, p (a k) = f (x i j k)) :
    ∃ t : Model i j →* G, p.comp t = f ∧ ∀ k, t (x i j k) = a k := by
  choose b hb using fun e => hp (f (u i j e))
  let c e := twist (a (i e)) (a (j e)) (b e)
  have he (e) : p (c e) = f (u i j e) := by
    unfold c
    rw [map_twist,ha,ha,hb,← map_twist,← relation]
  obtain ⟨t,ht,hu⟩ := realize i j a c fun e =>
    twist_fixed p hc _ _ _ ((he e).trans (hb e).symm)
  refine ⟨t,?_,ht⟩
  apply PresentedGroup.ext
  rintro (k|e)
  · change p (t (x i j k)) = _
    rw [ht,ha]
  · change p (t (u i j e)) = _
    rw [hu,he]

theorem lifts : Stallings.Lifts (Model i j) := by
  intro B C _ _ p hp hc f
  choose a ha using fun k => hp (f (x i j k))
  obtain ⟨t,ht,_⟩ := lifted i j hp hc f a ha
  exact ⟨t,ht⟩

theorem relation_ab {B : Type} [CommGroup B] (f : Model i j →* B) (e : β) :
    f (u i j e) = f (x i j (i e)) := by
  have h := congrArg f (relation i j e)
  rw [map_twist,twist,mul_comm _ (f (x i j (i e))),mul_inv_cancel_right] at h
  exact h

theorem extendAb {B : Type} [CommGroup B] (a : α → B) :
    ∃ f : Model i j →* B, ∀ k, f (x i j k) = a k := by
  obtain ⟨f,hf,_⟩ := realize i j a (fun e => a (i e)) (by
    intro e
    rw [twist,mul_comm _ (a (i e)),mul_inv_cancel_right])
  exact ⟨f,hf⟩

theorem stages : Stages (μ i j) := by
  obtain ⟨t,ht⟩ := extendAb i j (fun k => Abelianization.of (FreeGroup.of k))
  have he : t.comp (μ i j) = Abelianization.of := by
    apply FreeGroup.ext_hom
    intro k
    rw [MonoidHom.comp_apply,μ,FreeGroup.lift_apply_of,ht]
  let p := Abelianization.map (μ i j)
  have hp : p.comp t = Abelianization.of := by
    have ha (k) : (p.comp t) (x i j k) = Abelianization.of (x i j k) := by
      rw [MonoidHom.comp_apply,ht]
      exact congrArg Abelianization.of (show μ i j (FreeGroup.of k) = x i j k from
        FreeGroup.lift_apply_of)
    apply PresentedGroup.ext
    rintro (k|e)
    · exact ha k
    · change (p.comp t) (u i j e) = Abelianization.of (u i j e)
      rw [relation_ab,relation_ab i j Abelianization.of,ha]
  apply Stallings.Lifts.stages (lifts i j)
  constructor
  · have hl : Function.LeftInverse (Abelianization.lift t) p := by
      intro z
      obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (commutator (FreeGroup α)) z
      change Abelianization.lift t (Abelianization.of (μ i j b)) = Abelianization.of b
      rw [Abelianization.lift_apply_of]
      exact DFunLike.congr_fun he b
    exact hl.injective
  · intro z
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (commutator (Model i j)) z
    exact ⟨t b,DFunLike.congr_fun hp b⟩

theorem second_zero : Subsingleton (Surface.second ℤ (Model i j)) :=
  Fibre.superperfect (lifts i j)


def Covers : Prop :=
  ∀ a b : α, a ≠ b → ∃ e, (i e = a ∧ j e = b) ∨ (i e = b ∧ j e = a)

theorem pairwise (hp : Covers i j) [IsFreeGroup H] (f : Model i j →* H) (a b : α) :
    Commute (f (x i j a)) (f (x i j b)) := by
  by_cases h : a = b
  · rw [h]
  obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := hp a b h
  all_goals
    have hr := congrArg f (relation i j e)
    rw [map_twist] at hr
    first | exact (block hr).1 | exact (block hr).1.symm

theorem commutative_image (hp : Covers i j) [IsFreeGroup H] (f : Model i j →* H)
    (a b : Model i j) : Commute (f a) (f b) := by
  let K := Subgroup.closure (Set.range (f ∘ x i j))
  have : IsMulCommutative K := Subgroup.isMulCommutative_closure (by
    rintro _ ⟨k,rfl⟩ _ ⟨l,rfl⟩
    exact (pairwise i j hp f k l).eq)
  have hi : (⊤ : Subgroup (Model i j)) ≤ K.comap f := by
    rw [← PresentedGroup.closure_range_of (Set.range (rel i j)),Subgroup.closure_le]
    rintro _ ⟨k,rfl⟩
    rcases k with k|e
    · exact Subgroup.subset_closure ⟨k,rfl⟩
    · have hr := congrArg f (relation i j e)
      rw [map_twist] at hr
      change f (u i j e) ∈ K
      rw [(block hr).2]
      exact Subgroup.subset_closure ⟨i e,rfl⟩
  exact congrArg Subtype.val (mul_comm' (⟨f a,hi (Subgroup.mem_top a)⟩ : K)
    ⟨f b,hi (Subgroup.mem_top b)⟩)

theorem noncommutative : ¬Commute (FreeGroup.of (0 : Fin 2)) (FreeGroup.of 1) := by
  let p : F →* RibbonBlock.Aff 9 := FreeGroup.lift (fun k => ⟨negU,if k = 0 then 1 else 0⟩)
  intro h
  have he := congrArg RibbonBlock.Aff.shift (h.map p).eq
  unfold p at he
  rw [FreeGroup.lift_apply_of,FreeGroup.lift_apply_of,RibbonBlock.Aff.shift_mul,RibbonBlock.Aff.shift_mul] at he
  exact (by decide : ¬((1 : ZMod 9) + -1*0 = 0 + -1*1)) he

def CorankOne (B : Type) [Group B] : Prop :=
  (∃ f : B →* Multiplicative ℤ, Function.Surjective f) ∧
  ∀ f : B →* F, ¬ Function.Surjective f

theorem corank [Nonempty α] (hp : Covers i j) : CorankOne (Model i j) := by
  constructor
  · obtain ⟨k⟩ := ‹Nonempty α›
    obtain ⟨f,hf⟩ := extendAb i j (fun _ => Multiplicative.ofAdd (1 : ℤ))
    refine ⟨f,fun z => ⟨x i j k ^ z.toAdd,?_⟩⟩
    rw [map_zpow,hf]
    apply Multiplicative.toAdd.injective
    simp
  · intro f hf
    obtain ⟨a,ha⟩ := hf (FreeGroup.of 0)
    obtain ⟨b,hb⟩ := hf (FreeGroup.of 1)
    apply noncommutative
    rw [← ha,← hb]
    exact commutative_image i j hp f a b


theorem corank_red (h : CorankOne G) : CorankOne (red G) := by
  obtain ⟨⟨f,hf⟩,hn⟩ := h
  have he := (residual_comm G).trans (Abelianization.commutator_subset_ker f)
  exact ⟨⟨QuotientGroup.lift _ _ he,QuotientGroup.lift_surjective_of_surjective _ _ hf he⟩,
    fun g hg => hn (g.comp (reduceGroup G)) (hg.comp (QuotientGroup.mk'_surjective _))⟩

/-- A surjective comparison on all nilpotent stages preserves the obstruction
to an epimorphism to the rank-two free group. -/
theorem corank_of_stages {q : G →* H} (hq : Function.Surjective q)
    (hs : Stages q) (hc : CorankOne H) : CorankOne G := by
  obtain ⟨⟨f,hf⟩,hn⟩ := hc
  refine ⟨⟨f.comp q,hf.comp hq⟩,fun t ht => ?_⟩
  have hk : q.ker ≤ t.ker := by
    intro z hz
    apply MonoidHom.mem_ker.mpr
    apply Subgroup.mem_bot.mp
    rw [← Fibre.free_separated (Fin 2)]
    apply Subgroup.mem_iInf.mpr
    intro n
    apply lower_map t n
    apply quot_eq_one.mp
    apply (hs n).1
    rw [onStage_quot,show q z = 1 from hz,map_one,map_one]
  let E := (QuotientGroup.quotientKerEquivOfSurjective q hq).symm
  exact hn ((QuotientGroup.lift _ _ hk).comp E.toMonoidHom)
    ((QuotientGroup.lift_surjective_of_surjective _ _ ht hk).comp E.surjective)

theorem fg [Finite α] [Finite β] : Group.FG (Model i j) :=
  Group.fg_iff.mpr ⟨_,PresentedGroup.closure_range_of (Set.range (rel i j)),Set.finite_range _⟩

def Properties (G : Type) [Group G] (m : ℕ) : Prop :=
  IsParafree G m ∧ CorankOne G ∧ Classifying.NoTorsion G ∧
    WordHyperbolic G ∧ VirtuallyCompactSpecial G

theorem properties {m : ℕ} [Group.FG G] (hg : Genus G m) (hc : CorankOne G) :
    Properties (red G) m := by
  have hp := hg.parafree
  obtain ⟨e,he⟩ := hp.free_quotients.embed hp.1
  have : Group.FG (red G) := Group.fg_of_surjective (f := reduceGroup G)
    (QuotientGroup.mk'_surjective _)
  exact ⟨hp,corank_red hc,Pro.no_torsion he,Pro.hyperbolic_special he⟩

section Family

variable {m : ℕ} (a b : β → Fin m)

/-- Group-theoretic assertion for the ribbon disk presentation. -/
theorem group_result [Finite β] (hm : 2 ≤ m) (hc : Covers a b) :
    Stages (μ a b) ∧ CorankOne (Model a b) ∧
    Properties (red (Model a b)) m := by
  have : Nonempty (Fin m) := ⟨⟨0,by omega⟩⟩
  have := fg a b
  have hr := corank a b hc
  exact ⟨stages a b,hr,properties (Stallings.meridian_genus (stages a b)) hr⟩

/-- The abstract groups required in G(i) exist for each rank. -/
theorem theoremG_i_groups (m : ℕ) (hm : 2 ≤ m) :
    ∃ (B : Type) (_ : Group B), Group.FG B ∧
      (∃ v : FreeGroup (Fin m) →* B, Stages v) ∧
      Subsingleton (Surface.second ℤ B) ∧ CorankOne B ∧ Properties (red B) m := by
  let E := {r : Fin m × Fin m // r.1 < r.2}
  let a : E → Fin m := fun r => r.val.1
  let b : E → Fin m := fun r => r.val.2
  have hc : Covers a b := by
    intro k l hn
    rcases lt_or_gt_of_ne hn with h|h
    · exact ⟨⟨(k,l),h⟩,Or.inl ⟨rfl,rfl⟩⟩
    exact ⟨⟨(l,k),h⟩,Or.inr ⟨rfl,rfl⟩⟩
  obtain ⟨hs,hr,hp⟩ := group_result a b hm hc
  exact ⟨Model a b,inferInstance,fg a b,⟨μ a b,hs⟩,second_zero a b,hr,hp⟩

end Family

end Parafree.Pro.Homology.Revised.Ribbon

end
