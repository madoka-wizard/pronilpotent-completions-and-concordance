module

public import Parafree.IdealCoinvariants
public import Parafree.AffineTree

/-!
# An affine free module from the projectivity of the augmentation ideal

Reduce the coefficients of a splitting modulo 2. There is still an
equivariant evaluation of the affine module in the hyperplane of
augmentation one, whose stabilizers are finite.
-/

@[expose] public section

noncomputable section

namespace Parafree.Relative

universe u v

open scoped MonoidAlgebra

variable {G : Type u} [Group G]

theorem finite_stabilizer_of_sum {k : Type v} [CommRing k] [Nontrivial k]
    (x : k[G]) (hx : augmentation k G x = 1) (S : Subgroup G)
    (h : ∀ g ∈ S, unitVec k g * x = x) : Finite S := by
  classical
  have hn : ∃ a : G, x.coeff a ≠ 0 := by
    by_contra! hz
    have he : x = 0 := by ext a; exact hz a
    rw [he, map_zero] at hx
    exact zero_ne_one hx
  obtain ⟨a, ha⟩ := hn
  have hm (g : S) : g.val * a ∈ x.coeff.support := by
    rw [Finsupp.mem_support_iff]
    have he : (unitVec k g.val * x).coeff (g.val * a) = x.coeff a := by
      change (MonoidAlgebra.single g.val (1 : k) * x).coeff (g.val * a) = x.coeff a
      rw [MonoidAlgebra.coeff_single_mul_eq_mul_coeff a
        (fun _ _ => mul_right_inj _), one_mul]
    rw [h _ g.property] at he
    exact he.trans_ne ha
  exact Finite.of_injective (fun g : S => (⟨g.val * a, hm g⟩ : x.coeff.support))
    (fun g l he => Subtype.ext (mul_right_cancel (congrArg Subtype.val he)))

abbrev I (G : Type u) [Group G] := integral (⊤ : Subgroup G)

def reduction (G : Type u) [Group G] : (ZCoeff.{u})[G] →+* GroupRing G 2 :=
  MonoidAlgebra.mapRingHom G ((Int.castRingHom (ZMod 2)).comp ULift.ringEquiv.toRingHom)

@[simp] theorem reduction_vec (g : G) : reduction G (unitVec ZCoeff g) = regular G 2 g := by
  let f : ZCoeff.{u} →+* ZMod 2 := (Int.castRingHom (ZMod 2)).comp ULift.ringEquiv.toRingHom
  change MonoidAlgebra.mapRingHom G f (MonoidAlgebra.single g 1) =
    MonoidAlgebra.single g (1 : ZMod 2)
  rw [MonoidAlgebra.mapRingHom_single, map_one]

theorem reduction_aug (x : I G) : augmentation (ZMod 2) G (reduction G x.val) = 0 := by
  have hx := x.property
  have hh : ∀ a : (ZCoeff.{u})[G], augmentation (ZMod 2) G (reduction G (a * x.val)) = 0 := by
    generalize x.val = y at hx ⊢
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨g, _, rfl⟩ := hz
      intro a
      rw [difference, map_mul, map_sub, reduction_vec, map_one, map_mul, map_sub,
        show augmentation (ZMod 2) G (regular G 2 g) = 1 from augmentation_unitVec (ZMod 2) g,
        map_one, sub_self, mul_zero]
    | zero => intro a; rw [mul_zero, map_zero, map_zero]
    | add x y _ _ hx hy =>
      intro a
      rw [mul_add, map_add, map_add, hx, hy, add_zero]
    | smul r x _ hx =>
      intro a
      change augmentation (ZMod 2) G (reduction G (a * (r * x))) = 0
      rw [← mul_assoc, hx]
  simpa using hh 1

def reduceFree : (I G →₀ (ZCoeff.{u})[G]) →+ (I G →₀ GroupRing G 2) :=
  Finsupp.mapRange.addMonoidHom (reduction G).toAddMonoidHom

def evaluate : (I G →₀ GroupRing G 2) →ₗ[GroupRing G 2] GroupRing G 2 :=
  Finsupp.linearCombination _ fun x : I G => reduction G x.val

theorem eval_reduction (v : I G →₀ (ZCoeff.{u})[G]) :
    evaluate (reduceFree v) =
      reduction G (Finsupp.linearCombination (ZCoeff.{u})[G] (id : I G → I G) v).val := by
  induction v using Finsupp.induction with
  | zero => simp
  | single_add a b f _ _ ih =>
    rw [map_add, map_add, map_add, Submodule.coe_add, map_add, ih]
    have he : reduceFree (Finsupp.single a b) = Finsupp.single a (reduction G b) :=
      Finsupp.mapRange_single (hf := (reduction G).toAddMonoidHom.map_zero)
    rw [he, evaluate, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
    exact congrArg (fun z => z + reduction G (Finsupp.linearCombination _ id f).val)
      (map_mul (reduction G) b a.val).symm

theorem eval_aug (v : I G →₀ GroupRing G 2) :
    augmentation (ZMod 2) G (evaluate v) = 0 := by
  induction v using Finsupp.induction with
  | zero => rw [map_zero, map_zero]
  | single_add a b f _ _ ih =>
    rw [map_add, map_add, ih, add_zero, evaluate, Finsupp.linearCombination_single,
      smul_eq_mul, map_mul, reduction_aug, mul_zero]

end Parafree.Relative
