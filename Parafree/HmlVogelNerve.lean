module

public import Parafree.HmlVogelAcyclic
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The two compatible central discrepancies
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel

open Kan

variable {X Y W : ℕ → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)] [∀ i, Group (W i)]
  [Simplicial X] [Simplicial Y] [Simplicial W] {u : Morph X Y}
  {F G K : Type} [Group F] [Group G] [Group K] {n : ℕ}

variable {p : G →* K}

def gap (hc : p.ker ≤ Subgroup.center G) (f g : F →* G)
    (h : ∀ x, p (f x) = p (g x)) : F →* p.ker := by
  have hh (x : F) : f x * (g x)⁻¹ ∈ p.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,h,mul_inv_cancel]
  let d := Acyclic.difference f g (fun x => hc (hh x))
  exact ((Subgroup.center G).subtype.comp d).codRestrict p.ker hh

theorem integrate_gap (h : Low u) (hc : p.ker ≤ Subgroup.center G)
    (a : Y 1 →* p.ker) (b : X 0 →* p.ker)
    (hz : ∀ z : Y 2, a (d 0 z) * (a (d 1 z))⁻¹ * a (d 2 z) = 1)
    (ht : ∀ t : X 1, a (u.map 1 t) = b (d 0 t) * (b (d 1 t))⁻¹) :
    ∃ c : Y 0 →* p.ker, (∀ y : Y 1, c (d 0 y) * (c (d 1 y))⁻¹ = a y) ∧
      ∀ x : X 0, c (u.map 0 x) = b x := by
  let _ : CommGroup p.ker :=
    { __ := p.ker.toGroup
      mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp (hc y.property) x.val) }
  let A := MonoidHom.toAdditive (Abelianization.lift a)
  let B' := MonoidHom.toAdditive (Abelianization.lift b)
  obtain ⟨C,hC,hD⟩ := h.integrate A B' (by
    intro z
    obtain ⟨z,rfl⟩ := ab_surjective z
    rw [ab_one',map_add,map_sub,sub_eq_add_neg]
    exact congrArg Additive.ofMul (hz z)) (by
    intro t
    obtain ⟨t,rfl⟩ := ab_surjective t
    rw [induced_ab,ab_zero,map_sub,sub_eq_add_neg]
    exact congrArg Additive.ofMul (ht t))
  let c : Y 0 →* p.ker := MonoidHom.mk' (fun y => (C (ab y)).toMul) (by
    intro x y
    rw [ab_mul,map_add]
    rfl)
  refine ⟨c,fun y => ?_,fun x => congrArg Additive.toMul (hD (ab x))⟩
  have he := hC (ab y)
  rw [ab_zero,map_sub,sub_eq_add_neg] at he
  exact congrArg Additive.toMul he

theorem gap_cycle (v : Y 0 →* G) (a : Y 1 →* p.ker)
    (ha : ∀ y, (a y).val = v (d 0 y) * (v (d 1 y))⁻¹)
    (hc : p.ker ≤ Subgroup.center G) (z : Y 2) :
    a (d 0 z) * (a (d 1 z))⁻¹ * a (d 2 z) = 1 := by
  have ht : a (d 0 z) * a (d 2 z) = a (d 1 z) := by
    apply Subtype.ext
    rw [Subgroup.coe_mul,ha,ha,ha,dd (show 0 ≤ 0 by decide),
      dd (show 1 ≤ 1 by decide),dd (show 0 ≤ 1 by decide)]
    group
  rw [← ht,mul_inv_rev,← mul_assoc]
  have hi := Subgroup.mem_center_iff.mp ((Subgroup.center G).inv_mem
    (hc (a (d 2 z)).property)) (a (d 0 z)).val
  have comm : a (d 0 z) * (a (d 2 z))⁻¹ = (a (d 2 z))⁻¹ * a (d 0 z) := Subtype.ext hi
  rw [comm,mul_inv_cancel_right,inv_mul_cancel]

end Parafree.Pro.Homology.Revised.Vogel

end

/-!
## Lifting a compatible square through a central group extension
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel

open Kan

variable {X Y W : ℕ → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)] [∀ i, Group (W i)]
  [Simplicial X] [Simplicial Y] [Simplicial W] {u : Morph X Y}
  {F G K : Type} [Group F] [Group G] [Group K] {n : ℕ}

variable {p : G →* K}

theorem correct (v : F →* G) (c : F →* p.ker) (hc : p.ker ≤ Subgroup.center G) :
    ∃ r : F →* G, ∀ x, r x = (c x).val⁻¹ * v x := by
  refine ⟨MonoidHom.mk' (fun x => (c x).val⁻¹ * v x) ?_,fun _ => rfl⟩
  intro x y
  have he (z : G) : z * (c y).val⁻¹ = (c y).val⁻¹ * z :=
    Subgroup.mem_center_iff.mp ((Subgroup.center G).inv_mem (hc (c y).property)) z
  rw [map_mul,map_mul,Subgroup.coe_mul,mul_inv_rev,← mul_assoc _ (c y).val⁻¹,he]
  simp only [mul_assoc]

theorem Low.lift [IsFreeGroup (Y 0)] (h : Low u) (hp : Function.Surjective p)
    (hc : p.ker ≤ Subgroup.center G) (f : π X →* G) (k : π Y →* K)
    (he : p.comp f = k.comp (πmap u)) :
    ∃ l : π Y →* G, p.comp l = k ∧ l.comp (πmap u) = f := by
  obtain ⟨v,hv⟩ := Pro.free_lift p hp (k.comp q)
  have hv' (y : Y 0) : p (v y) = k (q y) := DFunLike.congr_fun hv y
  let a : Y 1 →* p.ker := gap hc (v.comp (d 0)) (v.comp (d 1))
    (fun y => (hv' _).trans ((congrArg k (coequal y)).trans (hv' _).symm))
  let b : X 0 →* p.ker := gap hc (v.comp (u.map 0)) (f.comp q)
    (fun x => (hv' _).trans (DFunLike.congr_fun he.symm (q x)))
  have ha (y : Y 1) : (a y).val = v (d 0 y) * (v (d 1 y))⁻¹ := rfl
  have hb (x : X 0) : (b x).val = v (u.map 0 x) * (f (q x))⁻¹ := rfl
  have ht (x : X 1) : a (u.map 1 x) = b (d 0 x) * (b (d 1 x))⁻¹ := by
    apply Subtype.ext
    rw [ha,Subgroup.coe_mul,Subgroup.coe_inv,hb,hb,u.face,u.face,coequal]
    group
  obtain ⟨c,hc₁,hc₀⟩ := integrate_gap h hc a b (gap_cycle v a ha hc) ht
  obtain ⟨r,hr⟩ := correct v c hc
  obtain ⟨l,hl⟩ := descends r (by
    intro y
    have hu := congrArg Subtype.val (hc₁ y)
    rw [Subgroup.coe_mul,Subgroup.coe_inv,ha] at hu
    have hs := mul_inv_eq_iff_eq_mul.mp hu
    rw [hr,hr,hs]
    group)
  refine ⟨l,?_,?_⟩
  · apply MonoidHom.ext
    intro y
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (B Y 0) y
    change p (l (q y)) = k (q y)
    rw [hl,hr,map_mul,map_inv,show p (c y).val = 1 from (c y).property,inv_one,one_mul,hv']
  apply MonoidHom.ext
  intro x
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (B X 0) x
  change l (q (u.map 0 x)) = f (q x)
  rw [hl,hr,hc₀,hb]
  group

end Parafree.Pro.Homology.Revised.Vogel

end

/-!
## Nilpotent comparison for arbitrary maps of free loop groups
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel

open Kan

variable {X Y W : ℕ → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)] [∀ i, Group (W i)]
  [Simplicial X] [Simplicial Y] [Simplicial W] {u : Morph X Y}
  {F G K : Type} [Group F] [Group G] [Group K] {n : ℕ}

theorem Low.full (h : Low u) : Acyclic.Full (πmap u) := by
  intro y
  obtain ⟨x,hx⟩ := h.first.2 (ab y)
  obtain ⟨g,rfl⟩ := ab_surjective x
  exact ⟨g,congrArg Additive.toMul hx⟩

theorem Low.level [IsFreeGroup (Y 0)] (h : Low u) (n : ℕ) :
    ∃ k : π Y →* Stage (π X) n, k.comp (πmap u) = quot (π X) n := by
  induction n with
  | zero =>
    refine ⟨1,MonoidHom.ext fun x => ?_⟩
    exact (quot_eq_one.mpr (Subgroup.mem_top x)).symm
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    let p := down (π X) (Nat.le_succ n)
    have hc : p.ker ≤ Subgroup.center (Stage (π X) (n+1)) := by
      unfold p
      rw [stage_down_ker]
      exact fun _ hx => Subgroup.mem_center_iff.mpr fun y =>
        (central_last (nil_stage _ _) hx y).symm.eq
    obtain ⟨l,_,hl⟩ := h.lift (stage_down_surjective (π X) (Nat.le_succ n))
      hc (quot (π X) (n+1)) k (by rw [hk];rfl)
    exact ⟨l,hl⟩

theorem Low.stages [IsFreeGroup (Y 0)] (h : Low u) : Orr.Stages (πmap u) := by
  intro n
  obtain ⟨v,hv⟩ := h.level n
  have he (x : π X) : v (πmap u x) = quot (π X) n x := DFunLike.congr_fun hv x
  have ht : (onStage (πmap u) n).comp v = quot (π Y) n :=
    h.full.nil_ext (fun a => by rw [MonoidHom.comp_apply,he,onStage_quot]) (nil_stage _ _)
  constructor
  · intro x y heq
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral (π X) n) x
    obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral (π X) n) y
    have hk : (quot (π Y) n).ker ≤ v.ker := by
      rw [quot,QuotientGroup.ker_mk']
      exact lowerCentral_le_ker _ (nil_stage _ _)
    have heq' : quot (π Y) n (πmap u a) = quot (π Y) n (πmap u b) := heq
    exact (he a).symm.trans ((eq_on_fibers hk heq').trans (he b))
  intro x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral (π Y) n) x
  exact ⟨v y,DFunLike.congr_fun ht y⟩

/-- Only relative integral homology in degrees one and two is needed for
this mapping property. -/
theorem Low.into_model [IsFreeGroup (Y 0)] [Group.FG (π Y)] (h : Low u)
    (hn : NormalBasis (πmap u)) (f : π X →* model .algebraic F) :
    ∃! k : π Y →* model .algebraic F, k.comp (πmap u) = f :=
  target h.stages hn f

end Parafree.Pro.Homology.Revised.Vogel

end

/-!
## Strict extension to the nerve over maps with acyclic cone
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Vogel

open Kan Kan.Cells Kan.Bouquet Kan.Edge

variable {X Y W : Shape} {F G K : Type} [Group F] [Group G] [Group K] {n : ℕ}

def πnerve (G : Type) [Group G] : G ≃* Fundamental (nerve G) :=
  (piBase G).trans (fundamentalIso _)

theorem read_class (v : X.Map (nerve G)) (x : Fundamental X) :
    πnerve G (classifyBack v x) = πmap v.loops x := by
  change fundamentalIso _ (piBase G ((piBase G).symm
    (v.loops.pi 0 ((fundamentalIso X).symm x)))) = _
  rw [MulEquiv.apply_symm_apply]
  change πmap v.loops (fundamentalIso X ((fundamentalIso X).symm x)) = _
  rw [MulEquiv.apply_symm_apply]

theorem πclassify (f : Fundamental X →* G) :
    πmap (classify f).loops = (πnerve G).toMonoidHom.comp f := by
  apply MonoidHom.ext
  intro x
  rw [← read_class,back_class]
  rfl

theorem read_comp (v : Y.Map (nerve G)) (u : X.Map Y) :
    classifyBack (v.comp u) = (classifyBack v).comp (πmap u.loops) := by
  apply MonoidHom.ext
  intro x
  apply (πnerve G).injective
  rw [read_class,Shape.Map.loops_comp,πmap_comp,MonoidHom.comp_apply,
    MonoidHom.comp_apply,read_class]

theorem read_injective : Function.Injective
    (classifyBack : X.Map (nerve G) → (Fundamental X →* G)) := by
  intro f g he
  rw [← class_back f,← class_back g,he]

/-- Every map into this nerve extends uniquely, before passing to homotopy
classes. Finite generation is needed only for the target of the test map. -/
theorem local_nerve {u : X.Map Y} [Group.FG (Fundamental Y)]
    (h : Low u.loops) (hn : NormalBasis (πmap u.loops))
    (f : X.Map (nerve (model .algebraic F))) :
    ∃! k : Y.Map (nerve (model .algebraic F)), k.comp u = f := by
  obtain ⟨k,hk,hk'⟩ := h.into_model hn (classifyBack f)
  refine ⟨classify k,read_injective (by rw [read_comp,back_class,hk]),?_⟩
  intro v hv
  have he : classifyBack v = k := hk' _ ((read_comp v u).symm.trans (congrArg classifyBack hv))
  exact (class_back v).symm.trans (congrArg classify he)

/-- The completion is also a local target. -/
theorem local_limit {u : X.Map Y} (h : Low u.loops) (f : X.Map (nerve (Completion F))) :
    ∃! k : Y.Map (nerve (Completion F)), k.comp u = f := by
  obtain ⟨k,hk,hk'⟩ := extend_completion h.stages (classifyBack f)
  refine ⟨classify k,read_injective (by rw [read_comp,back_class,hk]),?_⟩
  intro v hv
  have he : classifyBack v = k := hk' _ ((read_comp v u).symm.trans (congrArg classifyBack hv))
  exact (class_back v).symm.trans (congrArg classify he)

end Parafree.Pro.Homology.Revised.Vogel

end
