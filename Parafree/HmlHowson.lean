module

public import Parafree.HmlLocalRetractions
public import Parafree.CayleyUpper
public import Parafree.ProBrackets
public import Parafree.ProFunctor
public import Parafree.CommutatorWeights
public import Parafree.ProThrough
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Bounds on word distances and retractions
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open Coherence Coherence.Metric
open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} {C : Cayley G α}
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {H K : Subgroup G}

theorem Path.translate (h : C.Path x y S n) (g : G) :
    C.Path (g*x) (g*y) ((g * ·) '' S) n := by
  induction h with
  | nil x => rw [Set.image_singleton]; exact Path.nil _
  | cons h _ ih =>
    obtain ⟨e,rfl⟩ := h
    rw [Set.image_insert_eq]
    exact .cons ⟨e,mul_assoc _ _ _⟩ ih

theorem dist_left (C : Cayley G α) (g x y : G) :
    C.dist (g*x) (g*y) = C.dist x y := by
  obtain ⟨_,h⟩ := C.shortest x y
  obtain ⟨_,h'⟩ := C.shortest (g*x) (g*y)
  exact le_antisymm (h.translate g).le (by simpa only [inv_mul_cancel_left] using
    (h'.translate g⁻¹).le)

theorem dist_diff (C : Cayley G α) (x y : G) :
    C.dist 1 (x⁻¹*y) = C.dist x y := by
  simpa only [inv_mul_cancel] using C.dist_left x⁻¹ x y

theorem finite_ball [Finite α] (C : Cayley G α) (x : G) (n : ℕ) :
    {y | C.dist x y ≤ n}.Finite := by
  induction n generalizing x with
  | zero =>
    apply (Set.finite_singleton x).subset
    exact fun y hy => (C.dist_zero (Nat.eq_zero_of_le_zero hy)).symm
  | succ n ih =>
    have h := Set.finite_iUnion (fun e : α × Bool => ih (x*C.eval (letter e)))
    apply (h.insert x).subset
    intro y hy
    change C.dist x y ≤ n+1 at hy
    obtain ⟨S,hs⟩ := C.shortest x y
    unfold Side at hs
    generalize he : C.dist x y = j at hs
    cases hs with
    | nil => exact Or.inl rfl
    | cons h' ht =>
      obtain ⟨e,rfl⟩ := h'
      exact Or.inr (Set.mem_iUnion.mpr ⟨e,ht.le.trans (by omega)⟩)

structure Projection (C : Cayley G α) (T : Set G) (f : G → G) (k : ℕ) : Prop where
  mem : ∀ x, f x ∈ T
  fixes : ∀ x ∈ T, f x = x
  step : ∀ x y, C.edge x y → C.dist (f x) (f y) ≤ k

theorem projection [Finite α] (C : Cayley G α) (h : RetractsOnto H) :
    ∃ f k, C.Projection H f k := by
  obtain ⟨f,hf,he,hs⟩ := h
  have hh := Set.finite_iUnion (fun e : α × Bool => hs (C.eval (letter e)))
  obtain ⟨k,hk⟩ := (hh.image (C.dist 1)).bddAbove
  refine ⟨f,k,hf,he,?_⟩
  rintro x _ ⟨e,rfl⟩
  rw [← C.dist_diff]
  exact hk ⟨_,Set.mem_iUnion.mpr ⟨e,x,rfl⟩,rfl⟩

theorem Projection.avoids {f : G → G} (h : C.Projection T f k)
    (ho : C.Outside p (D+k) T) (hs : C.Path x y S n) :
    C.Bypass p D (f x) (f y) (k*n) := by
  induction hs with
  | nil x => exact bypass_self ((Nat.le_add_right _ _).trans (ho _ (h.mem x))) _
  | @cons x y z _ n he _ ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (bypass_short (h.step _ _ he) (ho _ (h.mem _))).append ih

end Parafree.Dehn.Cayley

end

/-!
## A quadratic lower bound for bypasses and the projected path estimate
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open Coherence Coherence.Metric
open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} {C : Cayley G α}
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {H K : Subgroup G}

theorem Bypass.lower (hb : C.Bypass p D l r n) (ha : C.LinearArea k)
    (he : C.dist l r = C.dist l p + C.dist p r) (hl : D ≤ C.dist p l) :
    D*D ≤ k*(C.dist l r + n) := by
  obtain ⟨w,hw,hw',h₁⟩ := C.central_word he hl
  obtain ⟨v,m,hv,hm,hv',h₂⟩ := detour_word hb
  have hh := ha.compare (C.lip_tent p D) (C.lip_level l) hw hv
    (mul_left_cancel (hw'.trans hv'.symm)) l
  rw [h₂,sub_zero] at hh
  have h₃ : ((D*D : ℕ) : ℤ) ≤ ((k*(C.dist l r + m) : ℕ) : ℤ) := by
    rw [Nat.cast_mul]
    exact h₁.trans ((le_abs_self _).trans hh)
  exact (Nat.cast_le.mp h₃).trans (Nat.mul_le_mul_left k (Nat.add_le_add_left hm _))

theorem Bypass.radius (hb : C.Bypass p D x y n) (he : i ≤ D) :
    C.Bypass p i x y n := by
  obtain ⟨S,m,hs,hm,ho⟩ := hb
  exact ⟨S,m,hs,hm,fun z hz => he.trans (ho _ hz)⟩

variable {f : G → G}

theorem Projection.detour (h : C.Projection T f j)
    (hl : C.Arm p D T l) (hr : C.Arm p D T r)
    (ho : C.Outside p D T) (hj : j ≤ D) :
    C.Bypass p (D-j) l r (D + j*(6*D) + D) := by
  obtain ⟨_,_,a,ha,h₁,h₂⟩ := hl
  obtain ⟨_,_,b,hb,h₃,h₄⟩ := hr
  have hd : C.dist a b ≤ 6*D := by
    have hh := C.tri a p b
    rw [C.symm a p] at hh
    omega
  obtain ⟨S,hs⟩ := C.shortest a b
  have hh := h.avoids (D := D-j) (by rwa [Nat.sub_add_cancel hj]) hs
  rw [h.fixes a ha,h.fixes b hb] at hh
  exact ((h₁.radius (Nat.sub_le _ _)).append (hh.mono (Nat.mul_le_mul_left j hd))).append
    (h₃.sym.radius (Nat.sub_le _ _))

theorem Projection.radius (h : C.Projection T f j) (ha : C.LinearArea k)
    (hl : C.Arm p D T l) (hr : C.Arm p D T r) (he : C.dist l r = C.dist l p + C.dist p r)
    (ho : C.Outside p D T) : D ≤ 2*j + k*((6+j*6)*2) := by
  by_cases hj : D ≤ 2*j
  · exact hj.trans (Nat.le_add_right _ _)
  let d := D-j
  have hd : 0 < d := by unfold d;omega
  have hd' : D ≤ 2*d := by unfold d;omega
  have hb := h.detour hl hr ho (by omega)
  have hu : d*d ≤ k*(C.dist l r + (D + j*(6*D) + D)) :=
    hb.lower ha he ((Nat.sub_le _ _).trans hl.1)
  have hu' : C.dist l r + (D + j*(6*D) + D) ≤ (6+j*6)*D := by
    rw [C.symm l p] at he
    have := hl.2.1
    have := hr.2.1
    rw [Nat.add_mul,← Nat.mul_assoc]
    omega
  have ht := hu.trans (Nat.mul_le_mul_left k (hu'.trans (Nat.mul_le_mul_left _ hd')))
  rw [← Nat.mul_assoc (6+j*6),← Nat.mul_assoc] at ht
  have hd'' := Nat.le_of_mul_le_mul_right ht hd
  unfold d at hd''
  omega

end Parafree.Dehn.Cayley

end

/-!
## Uniform control of all sides with endpoints in the subgroup
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open Coherence Coherence.Metric
open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} {C : Cayley G α}
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {H K : Subgroup G}

def Quasiconvex (C : Cayley G α) (T : Set G) : Prop :=
  ∃ D, ∀ {a b S}, a ∈ T → b ∈ T → C.Side a b S → C.Gap D S T

theorem Projection.quasiconvex {f : G → G} (h : C.Projection T f j)
    (harea : C.LinearArea k) : C.Quasiconvex T := by
  let R := 2*j + k*((6+j*6)*2)
  refine ⟨R,?_⟩
  intro a b S ha hb hs
  suffices hh : ∀ D, C.Gap D S T → C.Gap R S T from hh _ (side_le hs ha le_rfl)
  intro D
  induction D with
  | zero => exact fun hh => hh.mono (Nat.zero_le _)
  | succ D ih =>
    intro he
    by_cases hr : D+1 ≤ R
    · exact he.mono hr
    apply ih
    intro p hp
    by_contra hn
    have ho : C.Outside p (D+1) T := by
      intro z hz
      exact Nat.succ_le_of_lt (lt_of_not_ge (fun e => hn ⟨z,hz,e⟩))
    obtain ⟨l,r,hl,hr',he'⟩ := hs.arms hp ha hb he ho
    exact hr (h.radius harea hl hr' he' ho)

theorem quasi_of_retract [Finite α] (ha : C.LinearArea k)
    (h : RetractsOnto H) : C.Quasiconvex H := by
  obtain ⟨_,_,hh⟩ := C.projection h
  exact hh.quasiconvex ha

theorem Quasiconvex.fg [Finite α] (h : C.Quasiconvex H) : H.FG := by
  obtain ⟨D,hq⟩ := h
  let S := (H : Set G) ∩ {y | C.dist 1 y ≤ D+1+D}
  let U := Subgroup.closure S
  have he : U ≤ H := (Subgroup.closure_le _).mpr Set.inter_subset_left
  have hh {x y : G} {n : ℕ} {A : Set G} (hs : C.Path x y A n) (ha : C.Gap D A H)
      (hy : y ∈ H) {z : G} (hz : z ∈ H) (hd : C.dist x z ≤ D) : z⁻¹*y ∈ U := by
    induction hs generalizing z with
    | nil x =>
      exact Subgroup.subset_closure ⟨H.mul_mem (H.inv_mem hz) hy,
        by change C.dist 1 (z⁻¹*x) ≤ _;rw [C.dist_diff,C.symm];omega⟩
    | @cons x w y A n hw ht ih =>
      have hg : C.Gap D A H := fun p hp => ha p (Set.mem_insert_of_mem _ hp)
      obtain ⟨v,hv,hv'⟩ := hg w ht.src
      have hv'' : z⁻¹*v ∈ U := by
        apply Subgroup.subset_closure
        refine ⟨H.mul_mem (H.inv_mem hz) hv,?_⟩
        change C.dist 1 (z⁻¹*v) ≤ _
        rw [C.dist_diff]
        have := C.hop hw
        have := C.tri z w v
        have hh := C.tri z x w
        rw [C.symm z x] at hh
        omega
      have hh := U.mul_mem hv'' (ih hg hy hv hv')
      rwa [mul_assoc,mul_inv_cancel_left] at hh
  refine (Subgroup.fg_iff _).mpr ⟨S,le_antisymm he ?_,
    (C.finite_ball _ _).subset Set.inter_subset_right⟩
  intro y hy
  obtain ⟨A,hA⟩ := C.shortest 1 y
  simpa only [inv_one,one_mul] using
    hh hA (hq H.one_mem hy hA) hy H.one_mem (by simp)

end Parafree.Dehn.Cayley

end

/-!
## Quasiconvexity and finite generation of intersections
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open Coherence Coherence.Metric
open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} {C : Cayley G α}
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {H K : Subgroup G}

theorem Quasiconvex.inf [Finite α] (h : C.Quasiconvex H)
    (h' : C.Quasiconvex K) : C.Quasiconvex (↑(H ⊓ K : Subgroup G) : Set G) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := h'
  have he (g : G) : ∃ t : G, ∀ x ∈ H, x*g ∈ K → t ∈ H ∧ t*g ∈ K := by
    by_cases hw : ∃ x ∈ H, x*g ∈ K
    · obtain ⟨x,hx,hx'⟩ := hw
      exact ⟨x,fun _ _ _ => ⟨hx,hx'⟩⟩
    exact ⟨1,fun x hx hh => (hw ⟨x,hx,hh⟩).elim⟩
  choose t ht using he
  obtain ⟨D,hD⟩ := ((C.finite_ball 1 (i+j)).image (fun g => C.dist (t g) 1)).bddAbove
  refine ⟨i+D,?_⟩
  intro a b S ha hb hs p hp
  obtain ⟨x,hx,hx'⟩ := hi ha.1 hb.1 hs p hp
  obtain ⟨y,hy,hy'⟩ := hj ha.2 hb.2 hs p hp
  let g := x⁻¹*y
  have hg : C.dist 1 g ≤ i+j := by
    rw [C.dist_diff]
    have := C.tri x p y
    rw [C.symm x p] at this
    omega
  have heq : x*g = y := mul_inv_cancel_left _ _
  obtain ⟨htx,hty⟩ := ht g x hx (heq.symm ▸ hy)
  refine ⟨x*(t g)⁻¹,⟨H.mul_mem hx (H.inv_mem htx),?_⟩,?_⟩
  · have hh := K.mul_mem (show x*g ∈ K from heq.symm ▸ hy) (K.inv_mem hty)
    rwa [mul_inv_rev, mul_assoc, mul_inv_cancel_left] at hh
  have hh : C.dist (t g) 1 ≤ D := hD ⟨g,hg,rfl⟩
  have hh' : C.dist x (x*(t g)⁻¹) ≤ D := by
    simpa only [mul_one,mul_inv_cancel] using
      (C.dist_left x 1 (t g)⁻¹).trans_le ((C.dist_left (t g) 1 (t g)⁻¹).symm.trans_le
        (by simpa only [mul_one,mul_inv_cancel]))
  exact (C.tri p x _).trans (Nat.add_le_add hx' hh')

end Parafree.Dehn.Cayley

end

/-!
## Local quasiconvexity and the Howson property in every rank
-/

noncomputable section

namespace Parafree

open Coherence Dehn

universe u

variable {α G : Type u} [Group G]

/-- One finite generating alphabet for all finitely generated subgroups. -/
def LocallyQuasiconvex (G : Type u) [Group G] : Prop :=
  ∃ (β : Type u) (_ : Finite β) (C : Cayley G β) (δ : ℕ),
    C.ThinTriangles δ ∧ ∀ H : Subgroup G, H.FG → C.Quasiconvex H

def Howson (G : Type u) [Group G] : Prop :=
  ∀ H K : Subgroup G, H.FG → K.FG → (H ⊓ K).FG

theorem LocallyQuasiconvex.howson (h : LocallyQuasiconvex G) : Howson G := by
  obtain ⟨β,hβ,C,_,_,hq⟩ := h
  exact fun H K hh hk => ((hq H hh).inf (hq K hk)).fg

theorem WordHyperbolic.quasiconvex (h : WordHyperbolic G) (hr : LocalRetractions G) :
    LocallyQuasiconvex G := by
  obtain ⟨β,hβ,⟨P⟩⟩ := h
  obtain ⟨k,ha⟩ := Cayley.linear_area P
  exact ⟨β,hβ,P.cayley,_,ha.detours.thin,fun H hh => Cayley.quasi_of_retract ha (hr H hh)⟩

namespace Pro

variable {e : G →* P α}

theorem locally_quasiconvex [Group.FG G] (he : Function.Injective e) :
    LocallyQuasiconvex G :=
  (hyperbolic_special he).1.quasiconvex (local_retractions he)

/-- Neither the ambient subgroup nor the completion need be finitely generated. -/
theorem howson (he : Function.Injective e) : Howson G := by
  intro H K hh hk
  let L := H ⊔ K
  let _ := (Group.fg_iff_subgroup_fg L).mpr (hh.sup hk)
  have hl := (locally_quasiconvex (e := e.comp L.subtype)
    (he.comp L.subtype_injective)).howson
  have hf := Twin.fg_image (hl _ _ (fg_inside hh (show H ≤ L from le_sup_left))
    (fg_inside hk (show K ≤ L from le_sup_right))) L.subtype
  rw [Subgroup.map_inf _ _ _ L.subtype_injective,
    Subgroup.map_subgroupOf_eq_of_le (show H ≤ L from le_sup_left),
    Subgroup.map_subgroupOf_eq_of_le (show K ≤ L from le_sup_right)] at hf
  exact hf

end Pro

end Parafree

end

/-!
## Automorphisms fixing the preceding nilpotent quotient
-/

noncomputable section

namespace Parafree.Pro

universe u

variable {α G L : Type u} [Group G] [Group L] {n : ℕ}

theorem stage_down_surjective (G : Type u) [Group G] {i j : ℕ} (h : i ≤ j) :
    Function.Surjective (down G h) := by
  intro x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral G i) x
  exact ⟨quot G j y,rfl⟩

theorem stage_down_ker (G : Type u) [Group G] {i j : ℕ} (h : i ≤ j) :
    (down G h).ker = lowerCentral (Stage G j) i := by
  rw [← Magnus.map_lower (quot G j) (QuotientGroup.mk'_surjective _) i]
  ext x
  constructor
  · intro hx
    obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral G j) x
    exact Subgroup.mem_map.mpr ⟨y,quot_eq_one.mp hx,rfl⟩
  intro hx
  obtain ⟨y,hy,rfl⟩ := Subgroup.mem_map.mp hx
  exact quot_eq_one.mpr hy

theorem central_bijective (hn : 1 ≤ n) (hl : lowerCentral G (n+1) = ⊥)
    (f : G →* G) (h : ∀ x, f x*x⁻¹ ∈ lowerCentral G n) : Function.Bijective f := by
  let c : G →* Subgroup.center G :=
    { toFun := fun x => ⟨f x*x⁻¹,Subgroup.mem_center_iff.mpr fun y =>
        (central_last hl (h x) y).symm.eq⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := by
        intro x y
        apply Subtype.ext
        change f (x*y)*(x*y)⁻¹ = f x*x⁻¹*(f y*y⁻¹)
        rw [map_mul,mul_inv_rev, mul_assoc,← mul_assoc (f y),
          (central_last hl (h y) x⁻¹).eq,mul_assoc] }
  have hf (x : G) (hx : x ∈ lowerCentral G n) : f x = x := by
    have hc : lowerCentral G 1 ≤ c.ker :=
      lowerCentral_le_ker _ (Subgroup.lowerCentralSeries_one_eq_bot_iff.mpr inferInstance)
    have he := MonoidHom.mem_ker.mp (hc (Subgroup.lowerCentralSeries_antitone ⊤ hn hx))
    exact mul_inv_eq_one.mp (congrArg Subtype.val he)
  constructor
  · apply (MonoidHom.ker_eq_bot_iff _).mp
    apply bot_unique
    intro x hx
    have hm := h x
    rw [MonoidHom.mem_ker.mp hx,one_mul] at hm
    exact Subgroup.mem_bot.mpr ((hf x ((lowerCentral G n).inv_mem_iff.mp hm)).symm.trans hx)
  intro x
  exact ⟨(f x*x⁻¹)⁻¹*x,by rw [map_mul,map_inv,hf _ (h x),mul_inv_rev,inv_inv,
    mul_assoc,inv_mul_cancel,mul_one]⟩

theorem down_bijective (hn : 1 ≤ n) (f : Stage G (n+1) →* Stage G (n+1))
    (h : ∀ x, down G (Nat.le_succ n) (f x) = down G (Nat.le_succ n) x) :
    Function.Bijective f := by
  apply central_bijective hn (nil_stage _ _) f
  intro x
  rw [← stage_down_ker G (Nat.le_succ n),MonoidHom.mem_ker,map_mul,map_inv,h,mul_inv_cancel]

end Parafree.Pro

end

/-!
## Lifting a lower central marking without a Hopfian assumption
-/

noncomputable section

namespace Parafree.Pro

universe u

variable {α G L : Type u} [Group G] [Group L] {n : ℕ}

theorem lift_free_stage (f : Stage (FreeGroup α) (n+1) →* Stage (FreeGroup α) n) :
    ∃ g : Stage (FreeGroup α) (n+1) →* Stage (FreeGroup α) (n+1),
      ∀ x, down _ (Nat.le_succ n) (g x) = f x := by
  let F := FreeGroup α
  obtain ⟨g,hg⟩ := free_lift _ (stage_down_surjective F (Nat.le_succ n))
    (f.comp (quot F (n+1)))
  refine ⟨QuotientGroup.lift _ g (lowerCentral_le_ker _ (nil_stage _ _)),?_⟩
  intro x
  obtain ⟨y,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral F (n+1)) x
  exact DFunLike.congr_fun hg y

theorem raise_stage (j : FreeGroup α →* G) (hn : 1 ≤ n)
    (e : Stage G (n+1) ≃* Stage (FreeGroup α) (n+1))
    (h : Function.Bijective (onStage j n)) :
    Function.Bijective (onStage j (n+1)) := by
  let b := MulEquiv.ofBijective (onStage j n) h
  let f := b.symm.toMonoidHom.comp ((down G (Nat.le_succ n)).comp e.symm.toMonoidHom)
  obtain ⟨g,hg⟩ := lift_free_stage f
  let k := g.comp e.toMonoidHom
  have hk (x : Stage G (n+1)) : down _ (Nat.le_succ n) (k x) =
      b.symm (down G (Nat.le_succ n) x) := by
    change down _ _ (g (e x)) = _
    rw [hg]
    exact congrArg (fun y => b.symm (down G (Nat.le_succ n) y)) (e.symm_apply_apply x)
  have hl := down_bijective hn (k.comp (onStage j (n+1))) (by
    intro x
    rw [MonoidHom.comp_apply,hk,onStage_down]
    exact b.symm_apply_apply _)
  have hr := down_bijective hn ((onStage j (n+1)).comp k) (by
    intro x
    rw [MonoidHom.comp_apply,onStage_down,hk]
    exact b.apply_symm_apply _)
  refine ⟨fun _ _ he => hl.1 (congrArg k he),?_⟩
  intro y
  obtain ⟨x,hx⟩ := hr.2 y
  exact ⟨k x,hx⟩

end Parafree.Pro

end

/-!
## Unmarked free nilpotent quotients in arbitrary rank
-/

noncomputable section

namespace Parafree.Pro

universe u

variable {α G L : Type u} [Group G] [Group L] {n : ℕ}

/-- No compatibility of the stage isomorphisms is assumed. -/
def FreeQuotients (G : Type u) [Group G] (α : Type u) : Prop :=
  ∀ n : ℕ, Nonempty (Stage G n ≃* Stage (FreeGroup α) n)

theorem FreeQuotients.mark (h : FreeQuotients G α) :
    ∃ j : FreeGroup α →* G, ∀ n, Function.Bijective (onStage j n) := by
  obtain ⟨e⟩ := h 1
  obtain ⟨j,hj⟩ := free_lift (quot G 1) (QuotientGroup.mk'_surjective _)
    (e.symm.toMonoidHom.comp (quot (FreeGroup α) 1))
  have hb : onStage j 1 = e.symm.toMonoidHom := by
    apply MonoidHom.ext
    intro x
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral (FreeGroup α) 1) x
    exact DFunLike.congr_fun hj a
  refine ⟨j,?_⟩
  intro i
  induction i with
  | zero =>
    have hz (L : Type u) [Group L] (x : Stage L 0) : x = 1 := by
      obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral L 0) x
      exact quot_eq_one.mpr (Subgroup.mem_top a)
    exact ⟨fun x y _ => (hz _ x).trans (hz _ y).symm,
      fun x => ⟨1,(map_one _).trans (hz _ x).symm⟩⟩
  | succ i ih =>
    cases i with
    | zero => rw [hb];exact e.symm.bijective
    | succ i => exact raise_stage j (by omega) (h _).some ih

theorem FreeQuotients.to_limit (h : FreeQuotients G α) :
    ∃ e : G →* P α, e.ker = ⨅ n, lowerCentral G n := by
  obtain ⟨j,hj⟩ := h.mark
  let b (i : ℕ) := MulEquiv.ofBijective (onStage j i) (hj i)
  let v (i : ℕ) := (b i).symm.toMonoidHom.comp (quot G i)
  have he (i : ℕ) (g : G) : onStage j i (v i g) = quot G i g :=
    (b i).apply_symm_apply _
  obtain ⟨e,hv,_⟩ := universal v (by
    intro i k hi x
    apply (hj i).1
    rw [← onStage_down,he,he,down_quot])
  refine ⟨e,?_⟩
  ext x
  rw [MonoidHom.mem_ker,Subgroup.mem_iInf]
  constructor
  · intro hx i
    apply quot_eq_one.mp
    rw [← he,← hv,hx,map_one,map_one]
  intro hx
  apply coord_ext
  intro i
  apply (hj i).1
  rw [hv,he,quot_eq_one.mpr (hx i),map_one,map_one]

theorem FreeQuotients.embed (h : FreeQuotients G α)
    (hs : (⨅ n, lowerCentral G n) = ⊥) : ∃ e : G →* P α, Function.Injective e := by
  obtain ⟨e,he⟩ := h.to_limit
  exact ⟨e,(MonoidHom.ker_eq_bot_iff _).mp (he.trans hs)⟩

end Parafree.Pro

end

/-!
## Howson for parafree groups of arbitrary rank
-/

noncomputable section

namespace Parafree

universe u

variable {α G : Type u} [Group G] {r : ℕ}

open Pro

theorem Pro.FreeQuotients.howson (h : FreeQuotients G α)
    (hs : (⨅ n, lowerCentral G n) = ⊥) : Howson G := by
  obtain ⟨e,he⟩ := h.embed hs
  exact Pro.howson he

theorem IsParafree.free_quotients (h : IsParafree G r) :
    FreeQuotients G (ULift.{u} (Fin r)) := by
  intro n
  obtain ⟨e⟩ := h.2 n
  let f : FreeGroup (Fin r) ≃* FreeGroup (ULift.{u} (Fin r)) :=
    FreeGroup.freeGroupCongr Equiv.ulift.symm
  exact ⟨e.trans (QuotientGroup.congr _ _ f
    (Magnus.map_lower f.toMonoidHom f.surjective n))⟩

theorem IsParafree.howson (h : IsParafree G r) : Howson G :=
  h.free_quotients.howson h.1

theorem IsParafree.locally_quasiconvex [Group.FG G] (h : IsParafree G r) :
    LocallyQuasiconvex G := by
  obtain ⟨e,he⟩ := h.free_quotients.embed h.1
  exact Pro.locally_quasiconvex he

end Parafree

end
