module

public import Parafree.HmlFiniteSecond
public import Parafree.HmlIcoCover
public import Parafree.HmlFibreProduct
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The central extension of a possibly unnormalized integral cocycle
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Fibre

open Surface Finsupp

variable {B : Type} [Group B] {D E : Type} [AddCommGroup D] [AddCommGroup E]
  {c : B → B → D} (hc : Surface.Closed c)

include hc in
theorem zero_left (x : B) : c 1 x = c 1 1 := by
  have he := hc 1 1 x
  rwa [one_mul,one_mul,sub_self,zero_add,sub_eq_zero] at he

include hc in
theorem zero_right (x : B) : c x 1 = c 1 1 := by
  have he := hc x 1 1
  rwa [mul_one,mul_one,sub_add_cancel,sub_eq_zero,eq_comm] at he

include hc in
theorem associative (x y z : B) : c x y + c (x*y) z = c y z + c x (y*z) := by
  have h := hc x y z
  apply sub_eq_zero.mp
  rw [← neg_zero,← h]
  abel

structure Twist {B D : Type} [Group B] [AddCommGroup D]
    {c : B → B → D} (_ : Surface.Closed c) where
  base : B
  val : D

namespace Twist

variable {hc}

@[ext] theorem ext {u v : Twist hc} (h : u.base = v.base) (k : u.val = v.val) :
    u = v := by
  cases u
  cases v
  congr

instance : Group (Twist hc) where
  one := ⟨1,c 1 1⟩
  mul x y := ⟨x.base*y.base,x.val+y.val-c x.base y.base⟩
  inv x := ⟨x.base⁻¹,c x.base⁻¹ x.base + c 1 1 - x.val⟩
  one_mul x := ext (one_mul _) (by
    change c 1 1 + x.val - c 1 x.base = x.val
    rw [zero_left hc x.base]; abel)
  mul_one x := ext (mul_one _) (by
    change x.val + c 1 1 - c x.base 1 = x.val
    rw [zero_right hc x.base]; abel)
  mul_assoc x y z := ext (mul_assoc _ _ _) (by
    change x.val + y.val - c x.base y.base + z.val - c (x.base*y.base) z.base =
      x.val + (y.val + z.val - c y.base z.base) - c x.base (y.base*z.base)
    calc
      _ = x.val + y.val + z.val - (c x.base y.base + c (x.base*y.base) z.base) := by abel
      _ = _ := by rw [associative hc]; abel)
  inv_mul_cancel x := ext (inv_mul_cancel _) (by
    change c x.base⁻¹ x.base + c 1 1 - x.val + x.val - c x.base⁻¹ x.base = c 1 1
    abel)

variable (hc)

def proj : Twist hc →* B where
  toFun := base
  map_mul' _ _ := rfl
  map_one' := rfl

theorem onto : Function.Surjective (proj hc) := fun x => ⟨⟨x,0⟩,rfl⟩

theorem central : (proj hc).ker ≤ Subgroup.center (Twist hc) := by
  intro u hu
  change u.base = 1 at hu
  apply Subgroup.mem_center_iff.mpr
  intro v
  refine ext ?_ ?_
  · change v.base * u.base = u.base * v.base
    rw [hu,mul_one,one_mul]
  change v.val + u.val - c v.base u.base = u.val + v.val - c u.base v.base
  rw [hu,zero_left hc,zero_right hc,add_comm v.val]

def inc : Multiplicative D →* Twist hc where
  toFun x := ⟨1,x.toAdd + c 1 1⟩
  map_one' := ext rfl (zero_add _)
  map_mul' x y := ext (one_mul _).symm (by
    change x.toAdd + y.toAdd + c 1 1 = x.toAdd + c 1 1 + (y.toAdd + c 1 1) - c 1 1
    abel)

theorem exact_at (u : Twist hc) (hu : proj hc u = 1) :
    ∃ a : D, inc hc (Multiplicative.ofAdd a) = u :=
  ⟨u.val - c 1 1,ext hu.symm (sub_add_cancel _ _)⟩

theorem primitive (f : B →* Twist hc) (h : ∀ b, proj hc (f b) = b) :
    ∃ t : B → D, ∀ x y, c x y = t y - t (x*y) + t x := by
  refine ⟨fun x => (f x).val,fun x y => ?_⟩
  have he (x : B) : (f x).base = x := h x
  dsimp only
  rw [map_mul]
  change c x y = (f y).val - ((f x).val + (f y).val - c (f x).base (f y).base) + (f x).val
  rw [he,he]
  abel

end Twist

theorem vanishes (j : Central.Quot B →+ E) (hj : Function.Injective j)
    (h : ∃ t : B → E, ∀ x y : B,
      j (Central.quotient B (single (x,y) 1)) = t y - t (x*y) + t x) :
    Subsingleton (Surface.second ℤ B) := by
  obtain ⟨t,ht⟩ := h
  have hz (x : Surface.second ℤ B) : j (Central.embed B x) = 0 := by
    obtain ⟨a,rfl⟩ := Coeff.pi₂_surj (trivial ℤ B) x
    rw [Central.embed_cycle]
    exact Central.evaluates_zero (j.comp (Central.quotient B)) t ht a
  exact ⟨fun x y => Central.embed_injective B (hj ((hz x).trans (hz y).symm))⟩

theorem superperfect (h : Stallings.Lifts B) : Subsingleton (Surface.second ℤ B) := by
  let hc := Central.quotient_closed B
  obtain ⟨f,hf⟩ := h (Twist.proj hc) (Twist.onto hc) (Twist.central hc) (MonoidHom.id B)
  exact vanishes (B := B) (AddMonoidHom.id _) Function.injective_id
    (Twist.primitive hc f fun x => DFunLike.congr_fun hf x)

theorem A_h2 : Subsingleton (Surface.second ℤ Ico.A) := superperfect Ico.lifts

theorem A_h1 : Subsingleton (groupHomology.H1 (Orr.trivial Ico.A)) := by
  have hz (x : Ico.A) : Orr.letter x = 0 := by
    apply (Orr.first Ico.A).injective
    rw [Orr.first_letter,map_zero]
    exact congrArg Additive.ofMul (DFunLike.congr_fun (Ico.perfect Abelianization.of) x)
  constructor
  intro x y
  obtain ⟨a,rfl⟩ := Orr.letter_surj Ico.A x
  obtain ⟨b,rfl⟩ := Orr.letter_surj Ico.A y
  exact (hz a).trans (hz b).symm

end Parafree.Pro.Homology.Revised.Fibre

end

/-!
## An injective enlargement of coefficients in which every original element has a root
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Fibre

open Finsupp

variable (D : Type) [AddCommGroup D] (n : ℕ)

namespace Adjoin

abbrev Aux := D × (D →₀ ℤ)

def rel : (D →₀ ℤ) →ₗ[ℤ] Aux D :=
  (linearCombination ℤ (id : D → D)).prod (-(n • LinearMap.id))

abbrev New := Aux D ⧸ (rel D n).range

def j : D →+ New D n := ((rel D n).range.mkQ.comp (LinearMap.inl ℤ _ _)).toAddMonoidHom

theorem injective (hn : n ≠ 0) : Function.Injective (j D n) := by
  intro x y he
  have hz : j D n (x-y) = 0 := by rw [map_sub,he,sub_self]
  obtain ⟨w,hw⟩ := (Submodule.Quotient.mk_eq_zero (rel D n).range).mp
    (show (rel D n).range.mkQ (x-y,0) = 0 from hz)
  have he' : -(n • w) = 0 := congrArg Prod.snd hw
  have h0 : w = 0 := nsmul_right_injective hn
    ((neg_eq_zero.mp he').trans (smul_zero n).symm)
  rw [h0,map_zero] at hw
  exact sub_eq_zero.mp (congrArg Prod.fst hw.symm)

theorem root (x : D) : ∃ t : New D n, n • t = j D n x := by
  let w := single x (1 : ℤ)
  let q := (rel D n).range.mkQ
  refine ⟨q (0,w),?_⟩
  have h : q ((x,0) - n • (0,w)) = 0 := by
    apply (Submodule.Quotient.mk_eq_zero (rel D n).range).mpr
    refine ⟨w,Prod.ext ?_ ?_⟩
    · change linearCombination ℤ (id : D → D) w = x - n • (0:D)
      rw [smul_zero,sub_zero]
      exact (linearCombination_single _ _ _).trans (one_smul _ _)
    change -(n • w) = 0 - n • w
    rw [zero_sub]
  rw [map_sub,map_nsmul,sub_eq_zero] at h
  exact h.symm

theorem root_of_dvd {m : ℕ} (hm : m ∣ n) (x : D) : ∃ t : New D n, m • t = j D n x := by
  obtain ⟨t,ht⟩ := root D n x
  obtain ⟨l,hl⟩ := hm
  exact ⟨l • t,by rw [← mul_smul,← hl]; exact ht⟩

end Adjoin

end Parafree.Pro.Homology.Revised.Fibre

end

/-!
## Correcting lifts of torsion generators after change of coefficients
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Fibre

open Surface Finsupp

variable {B : Type} [Group B] {D E : Type} [AddCommGroup D] [AddCommGroup E]
  {c : B → B → D} (hc : Surface.Closed c)

namespace Twist

variable (j : D →+ E)

include hc in
theorem change_closed : Surface.Closed (fun x y => j (c x y)) := by
  intro x y z
  rw [← map_sub,← map_add,← map_sub,hc,map_zero]

def change : Twist hc →* Twist (change_closed hc j) where
  toFun x := ⟨x.base,j x.val⟩
  map_mul' u v := ext rfl (by
    change j (u.val + v.val - c u.base v.base) =
      j u.val + j v.val - j (c u.base v.base)
    rw [map_sub,map_add])
  map_one' := rfl

theorem change_inc (a : D) : change hc j (inc hc (Multiplicative.ofAdd a)) =
    inc (change_closed hc j) (Multiplicative.ofAdd (j a)) :=
  ext rfl (map_add _ _ _)

variable {m : ℕ}

theorem root_lift (hj : ∀ a, ∃ t, m • t = j a) (x : B) (hx : x^m = 1) :
    ∃ u : Twist (change_closed hc j), proj _ u = x ∧ u^m = 1 := by
  let v : Twist hc := ⟨x,0⟩
  obtain ⟨a,ha⟩ := exact_at hc (v^m) (by rw [map_pow]; exact hx)
  obtain ⟨t,ht⟩ := hj a
  let hc' := change_closed hc j
  let s := inc hc' (Multiplicative.ofAdd t)
  have he : s^m = (change hc j v)^m := by
    rw [← map_pow (change hc j),← ha,change_inc,← ht]
    exact (map_pow (inc hc') _ m).symm.trans (congrArg (inc hc') (ofAdd_nsmul _ _).symm)
  have hs : s ∈ (proj hc').ker := rfl
  have ha' : Commute (change hc j v) s :=
    Subgroup.mem_center_iff.mp (central hc' hs) _
  refine ⟨change hc j v * s⁻¹,?_,?_⟩
  · rw [map_mul,map_inv,MonoidHom.mem_ker.mp hs,inv_one,mul_one]
    rfl
  rw [ha'.inv_right.mul_pow,inv_pow,he,mul_inv_cancel]

theorem lift_pair [NeZero m] (hj : ∀ a, ∃ t, m • t = j a) (f : X m →* B) :
    ∃ u : X m →* Twist (change_closed hc j), (proj _).comp u = f := by
  choose v hv ht using fun i => root_lift hc j hj (f (basis m i))
    (by rw [← map_pow,basis_pow,map_one])
  refine ⟨pair v ht,Fibre.ext ?_⟩
  intro i
  rw [MonoidHom.comp_apply,pair_basis,hv]

end Twist

end Parafree.Pro.Homology.Revised.Fibre

end
