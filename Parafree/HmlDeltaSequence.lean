module

public import Parafree.HmlRelativeBound
public import Parafree.HmlDimensionTest
public import Parafree.ProEval
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The integral augmentation kernel of a group set
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits Relative
open scoped MonoidAlgebra

variable {G X Y : Type} [Group G] [MulAction G X]

abbrev pt (x : X) : ℤ[X] := MonoidAlgebra.single x 1

def sum (X : Type) : ℤ[X] →ₗ[ℤ] ℤ :=
  (Finsupp.linearCombination ℤ fun _ => (1 : ℤ)) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

theorem single_sum (x : X) (n : ℤ) : sum X (MonoidAlgebra.single x n) = n := by
  change Finsupp.linearCombination ℤ (fun _ : X => (1 : ℤ)) (Finsupp.single x n) = n
  rw [Finsupp.linearCombination_single,smul_eq_mul,mul_one]

theorem sum_pt (x : X) : sum X (pt x) = 1 := single_sum x 1

theorem pt_span {P : ℤ[X] → Prop} (zero : P 0) (pt' : ∀ x : X, P (pt x))
    (plus : ∀ x y, P x → P y → P (x+y)) (scale : ∀ (r : ℤ) x, P x → P (r • x))
    (v : ℤ[X]) : P v := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => exact zero
  | add x y hx hy => exact plus x y hx hy
  | single x n =>
    simpa only [pt,MonoidAlgebra.smul_single',mul_one] using scale n (pt x) (pt' x)

abbrev kernel (X : Type) := (sum X).ker

variable (G X) in
def ε : Rep.ofMulAction ℤ G X ⟶ Rep.trivial ℤ G ℤ :=
  Rep.ofHom ⟨sum X,fun g => by
    apply LinearMap.ext
    intro v
    change sum X (Representation.ofMulAction ℤ G X g v) = sum X v
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
    | single x n => rw [Representation.ofMulAction_single,single_sum,single_sum]⟩

abbrev D (G X : Type) [Group G] [MulAction G X] : Rep.{0} ℤ G :=
  Rep.of (ε G X).hom.ker.toRepresentation

variable (G X) in
def ι : D G X ⟶ Rep.ofMulAction ℤ G X :=
  Rep.ofHom ⟨(kernel X).subtype,fun _ => rfl⟩

def sequence (G X : Type) [Group G] [MulAction G X] : ShortComplex (Rep.{0} ℤ G) :=
  ShortComplex.mk (ι G X) (ε G X) (by
    ext x
    exact (show sum X x.val = 0 from x.property))

theorem exact_sequence (G X : Type) [Group G] [MulAction G X] [Nonempty X] :
    (sequence G X).ShortExact := by
  refine { exact := (Pro.Dimension.exact_at _).mpr ?_
           mono_f := (Rep.mono_iff_injective _).mpr ?_
           epi_g := (Rep.epi_iff_surjective _).mpr ?_ }
  · intro y
    change sum X y = 0 ↔ ∃ z : kernel X, z.val = y
    exact ⟨fun h => ⟨⟨y,h⟩,rfl⟩,fun ⟨z,hz⟩ => hz ▸ z.property⟩
  · exact (kernel X).injective_subtype
  · exact fun n => ⟨_,single_sum (Classical.arbitrary X) n⟩

theorem ground_free (G X : Type) [Group G] [MulAction G X] : Module.Free ℤ (D G X) := by
  let _ : Module.Free ℤ ℤ[X] := Module.Free.of_equiv
    (MonoidAlgebra.coeffLinearEquiv ℤ (M := X)).symm
  exact Pro.Homology.Revised.sub_free (kernel X).subtype (kernel X).injective_subtype

end Parafree.Adic.Delta

end

/-!
## The point differences generate the integral augmentation kernel
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits Relative
open scoped MonoidAlgebra

variable {G X Y : Type} [Group G] [MulAction G X]

def diff (x y : X) : kernel X :=
  ⟨pt x - pt y,by rw [LinearMap.mem_ker,map_sub,sum_pt,sum_pt,sub_self]⟩

theorem diff_self (x : X) : diff x x = 0 := Subtype.ext (sub_self _)

theorem diff_sub (x y z : X) : diff x z - diff y z = diff x y :=
  Subtype.ext (sub_sub_sub_cancel_right _ _ _)

theorem diff_action (a : G) (x y : X) :
    (D G X).ρ a (diff x y) = diff (a • x) (a • y) := by
  apply Subtype.ext
  change Representation.ofMulAction ℤ G X a (pt x - pt y) = pt (a • x) - pt (a • y)
  rw [map_sub]
  exact congrArg₂ (· - ·) (Representation.ofMulAction_single _ _ _)
    (Representation.ofMulAction_single _ _ _)

def project (o : X) : ℤ[X] →ₗ[ℤ] kernel X :=
  LinearMap.codRestrict (kernel X) (LinearMap.id - (sum X).smulRight (pt o)) (fun v => by
    change sum X (v - sum X v • pt o) = 0
    rw [map_sub,map_smul,sum_pt,smul_eq_mul,mul_one,sub_self])

theorem project_pt (o x : X) : project o (pt x) = diff x o := by
  apply Subtype.ext
  change pt x - sum X (pt x) • pt o = _
  rw [sum_pt,one_smul]
  rfl

theorem project_diff (o : X) (z : kernel X) : project o z.val = z := by
  apply Subtype.ext
  change z.val - sum X z.val • pt o = z.val
  rw [show sum X z.val = 0 from z.property,zero_smul,sub_zero]

theorem diff_span (o : X) {P : kernel X → Prop} (zero : P 0) (h : ∀ x, P (diff x o))
    (plus : ∀ x y, P x → P y → P (x+y)) (scale : ∀ (r : ℤ) x, P x → P (r • x))
    (v : kernel X) : P v := by
  have he (z : ℤ[X]) : P (project o z) := by
    refine pt_span (P := fun y => P (project o y)) ?_ ?_ ?_ ?_ z
    · rwa [map_zero]
    · intro a;rw [project_pt];exact h _
    · intro a b ha hb;rw [map_add];exact plus _ _ ha hb
    · intro r a ha;rw [map_smul];exact scale r _ ha
  simpa only [project_diff] using he v.val

variable [AddCommGroup Y]

def eval (b : X → Y) : ℤ[X] →ₗ[ℤ] Y :=
  (Finsupp.linearCombination ℤ b).comp (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap

theorem eval_pt (b : X → Y) (x : X) : eval b (pt x) = b x := by
  change Finsupp.linearCombination ℤ b (Finsupp.single x 1) = b x
  rw [Finsupp.linearCombination_single,one_smul]

def integrate (b : X → Y) : kernel X →ₗ[ℤ] Y := (eval b).comp (kernel X).subtype

theorem integrate_diff (b : X → Y) (x y : X) : integrate b (diff x y) = b x - b y := by
  change eval b (pt x - pt y) = _
  rw [map_sub,eval_pt,eval_pt]

end Parafree.Adic.Delta

end

/-!
## Universal property of the module of point differences
-/

noncomputable section

namespace Parafree.Adic.Delta

open CategoryTheory CategoryTheory.Limits Relative
open scoped MonoidAlgebra

variable {G X Y : Type} [Group G] [MulAction G X]

variable (G X) in
abbrev Mod := (D G X).ρ.asModule

variable (G X) in
def identify : Mod G X ≃+ kernel X := (D G X).ρ.asModuleEquiv.toAddEquiv

def delta (G : Type) [Group G] [MulAction G X] (x y : X) : Mod G X :=
  (identify G X).symm (diff x y)

theorem delta_self (x : X) : delta G x x = 0 := by rw [delta,diff_self,map_zero]

theorem delta_sub (x y z : X) : delta G x z - delta G y z = delta G x y := by
  rw [delta,delta,← map_sub,diff_sub,delta]

theorem delta_action (a : G) (x y : X) :
    delta G (a • x) (a • y) = unitVec ℤ a • delta G x y := by
  change (D G X).ρ.asModuleEquiv.symm (diff (a • x) (a • y)) = _
  rw [← diff_action]
  exact (D G X).ρ.asModuleEquiv_symm_map_rho a (diff x y)

theorem delta_span (o : X) {P : Mod G X → Prop} (zero : P 0) (h : ∀ x, P (delta G x o))
    (plus : ∀ x y, P x → P y → P (x+y)) (scale : ∀ (r : ℤ) x, P x → P (r • x))
    (v : Mod G X) : P v := by
  have he (z : kernel X) : P ((identify G X).symm z) := by
    refine diff_span o (P := fun a => P ((identify G X).symm a)) ?_ h ?_ ?_ z
    · rwa [map_zero]
    · intro a b ha hb;rw [map_add];exact plus _ _ ha hb
    · intro r a ha;rw [map_zsmul];exact scale r _ ha
  simpa only [AddEquiv.symm_apply_apply] using he (identify G X v)

variable [AddCommGroup Y] [Module ℤ[G] Y]

theorem delta_ext {f g : Mod G X →ₗ[ℤ[G]] Y} (o : X)
    (h : ∀ x, f (delta G x o) = g (delta G x o)) : f = g := by
  apply LinearMap.ext
  intro v
  refine delta_span o (P := fun y => f y = g y) ?_ h ?_ ?_ v
  · rw [map_zero,map_zero]
  · intro x y hx hy;rw [map_add,map_add,hx,hy]
  · intro r x hx;rw [map_zsmul,map_zsmul,hx]

theorem delta_lift (o : X) (b : X → Y) (hb : ∀ (g : G) (x y : X),
    b (g • x) - b (g • y) = unitVec ℤ g • (b x - b y)) :
    ∃ l : Mod G X →ₗ[ℤ[G]] Y, ∀ x y, l (delta G x y) = b x - b y := by
  let d := (integrate b).toAddMonoidHom.comp (identify G X).toAddMonoidHom
  have hd (x y : X) : d (delta G x y) = b x - b y := by
    change integrate b (identify G X ((identify G X).symm (diff x y))) = _
    rw [AddEquiv.apply_symm_apply,integrate_diff]
  have hu (g : G) (v : Mod G X) : d (unitVec ℤ g • v) = unitVec ℤ g • d v := by
    refine delta_span o (P := fun z => d (unitVec ℤ g • z) = unitVec ℤ g • d z)
      ?_ ?_ ?_ ?_ v
    · simp
    · intro x;rw [← delta_action,hd,hd,hb]
    · intro x y hx hy;rw [smul_add,map_add,map_add,hx,hy,smul_add]
    · intro r x hx;rw [smul_comm,map_zsmul,map_zsmul,hx,smul_comm]
  have hs (r : ℤ) (x : Mod G X) :
      d (algebraMap ℤ ℤ[G] r • x) = algebraMap ℤ ℤ[G] r • d x := by
    have he : algebraMap ℤ ℤ[G] r = (r : ℤ[G]) := by
      simpa only [Int.cast_id] using map_intCast (algebraMap ℤ ℤ[G]) r
    rw [he,Int.cast_smul_eq_zsmul,Int.cast_smul_eq_zsmul,map_zsmul]
  exact ⟨⟨d,Pro.check_units d hu hs⟩,hd⟩

end Parafree.Adic.Delta

end
