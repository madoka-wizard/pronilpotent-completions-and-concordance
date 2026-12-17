module

public import Parafree.Wreath

/-!
# Lifts and coset representatives

The extra coordinate z at the base coset removes the need to delete the
identity from the finite quotient. It changes the homomorphism on U by
conjugation, which is essential when the target is nonabelian.
-/

@[expose] public section

namespace Parafree.Wreath.Transversal

universe u v w

variable {G : Type u} [Group G] {U : Subgroup G} [U.Normal]
  {D : Type v} [Group D] {B : Type w} [Group B]
  (s : Transversal U) (π : D →* B) (f : U →* B)

abbrev Over := HomLifts (project π (G ⧸ U)) (s.induce f 1)

variable {s π f}

theorem over_right (A : s.Over π f) (g : G) :
    (A.val g).right = QuotientGroup.mk' U g :=
  congrArg RegularWreathProduct.right (DFunLike.congr_fun A.property g)

theorem over_left (A : s.Over π f) (g : G) (q : G ⧸ U) :
    π ((A.val g).left q) = f (s.loop g q) := by
  have hh : π ((A.val g).left q) = (s.induce f 1 g).left q :=
    congrArg (fun w : B ≀ᵣ (G ⧸ U) => w.left q) (DFunLike.congr_fun A.property g)
  simpa using hh

theorem over_mul (A : s.Over π f) (g h : G) (q : G ⧸ U) :
    (A.val (g * h)).left q =
      (A.val g).left q * (A.val h).left ((QuotientGroup.mk' U g)⁻¹ * q) := by
  rw [map_mul, RegularWreathProduct.mul_left, Pi.mul_apply, over_right]

def restrict (A : s.Over π f) (z : π.ker) : U →* D where
  toFun u := z.val⁻¹ * (A.val u).left 1 * z.val
  map_one' := by simp
  map_mul' u v := by
    have hu : QuotientGroup.mk' U u = 1 := (QuotientGroup.eq_one_iff _).mpr u.property
    simp only [Subgroup.coe_mul, over_mul, hu, inv_one, one_mul, mul_assoc, mul_inv_cancel_left]

def restrictLift (A : s.Over π f) (z : π.ker) : HomLifts π f :=
  ⟨restrict A z, by
    apply MonoidHom.ext
    intro u
    change π (z.val⁻¹ * (A.val u).left 1 * z.val) = f u
    rw [map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp z.property,
      over_left, loop_subgroup, inv_one, one_mul, mul_one]⟩

def coordinates (A : s.Over π f) (z : π.ker) (q : G ⧸ U) : π.ker :=
  ⟨(A.val (s.rep q)).left q * z.val, by
    rw [MonoidHom.mem_ker, map_mul, over_left, loop_rep, map_one,
      MonoidHom.mem_ker.mp z.property, one_mul]⟩

variable (s) in
def induceLift (φ : HomLifts π f) (t : G ⧸ U → π.ker) : s.Over π f :=
  ⟨s.induce φ.val (fun q => (t q).val), by
    apply MonoidHom.ext
    intro g
    refine RegularWreathProduct.ext ?_ rfl
    funext q
    change π ((s.induce φ.val (fun q => (t q).val) g).left q) = _
    have ht (x : G ⧸ U) : π (t x).val = 1 := (t x).property
    have hφ (u : U) : π (φ.val u) = f u := DFunLike.congr_fun φ.property u
    simp only [induce_left, map_mul, map_inv, ht, hφ, Pi.one_apply]⟩

theorem restrict_induce (φ : HomLifts π f) (t : G ⧸ U → π.ker) :
    restrictLift (s.induceLift φ t) (t 1) = φ := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro u
  have hu : QuotientGroup.mk' U u = 1 := (QuotientGroup.eq_one_iff _).mpr u.property
  change (t 1).val⁻¹ * (s.induce φ.val (fun q => (t q).val) u).left 1 * (t 1).val = _
  rw [induce_left, loop_subgroup, hu, inv_one, one_mul, mul_assoc _ (φ.val u),
      inv_mul_cancel_left, inv_mul_cancel_right]

theorem coordinates_induce (φ : HomLifts π f) (t : G ⧸ U → π.ker) :
    coordinates (s.induceLift φ t) (t 1) = t := by
  funext q
  apply Subtype.ext
  change (s.induce φ.val (fun q => (t q).val) (s.rep q)).left q * (t 1).val = _
  rw [induce_left, loop_rep, map_one, mul_one, s.proj, inv_mul_cancel, inv_mul_cancel_right]

theorem induce_restrict (A : s.Over π f) (z : π.ker) :
    s.induceLift (restrictLift A z) (coordinates A z) = A := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro g
  refine RegularWreathProduct.ext ?_ (over_right A g).symm
  funext q
  have hm := congrArg (fun g : G => (A.val g).left q) (s.rep_loop g q)
  rw [over_mul, over_mul, s.proj, inv_mul_cancel] at hm
  change ((A.val (s.rep q)).left q * z.val) *
      (z.val⁻¹ * (A.val (s.loop g q)).left 1 * z.val) *
      ((A.val (s.rep ((QuotientGroup.mk' U g)⁻¹ * q))).left
        ((QuotientGroup.mk' U g)⁻¹ * q) * z.val)⁻¹ = (A.val g).left q
  apply mul_inv_eq_iff_eq_mul.mpr
  simpa only [mul_assoc, mul_inv_cancel_left] using congrArg (· * z.val) hm

theorem coordinates_one (A : s.Over π f) (z : π.ker) :
    coordinates A z 1 = z := by
  apply Subtype.ext
  change (A.val (s.rep 1)).left 1 * z.val = z.val
  simp [s.one]

variable (s π f) in
def liftsEquiv :
    (HomLifts π f × (G ⧸ U → π.ker)) ≃ (s.Over π f × π.ker) where
  toFun x := (s.induceLift x.1 x.2, x.2 1)
  invFun x := (restrictLift x.1 x.2, coordinates x.1 x.2)
  left_inv _ := Prod.ext (restrict_induce _ _) (coordinates_induce _ _)
  right_inv _ := Prod.ext (induce_restrict _ _) (coordinates_one _ _)

end Parafree.Wreath.Transversal
