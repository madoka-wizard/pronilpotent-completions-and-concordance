module

public import Parafree.HmlIndSpan
public import Parafree.HmlDerivativeBasis
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Reduction modulo two and exact division of integral group-ring elements
-/

noncomputable section

namespace Parafree.Pro.Integral

open Fractions Relative Translate Induce
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {e : G →* P α} {M : Model G 2}
  {H A C : Subgroup G} {n : ℕ} {b : Fin n → G}

def modTwo (G : Type) [Group G] : ℤ[G] →+* (ZMod 2)[G] :=
  MonoidAlgebra.mapRingHom G (Int.castRingHom (ZMod 2))

theorem coeff_modTwo (x : ℤ[G]) (g : G) : (modTwo G x).coeff g = (x.coeff g : ZMod 2) :=
  MonoidAlgebra.coeff_mapRingHom (Int.castRingHom (ZMod 2)) x g

theorem modTwo_unit (g : G) : modTwo G (unitVec ℤ g) = unitVec (ZMod 2) g := by
  change MonoidAlgebra.mapRingHom G (Int.castRingHom (ZMod 2))
    (MonoidAlgebra.single g 1) = MonoidAlgebra.single g 1
  rw [MonoidAlgebra.mapRingHom_single,map_one]

theorem modTwo_diff (g : G) : modTwo G (difference ℤ g) = difference (ZMod 2) g := by
  rw [difference,difference,map_sub,modTwo_unit,map_one]

theorem modTwo_surj (G : Type) [Group G] : Function.Surjective (modTwo G) := by
  intro x
  refine ⟨MonoidAlgebra.ofCoeff (x.coeff.mapRange (fun a => (a.val : ℤ)) (by simp)),?_⟩
  ext g
  rw [coeff_modTwo]
  simp

theorem divide {x : ℤ[G]} (h : modTwo G x = 0) : ∃ y : ℤ[G], x = (2 : ℕ) • y := by
  refine ⟨MonoidAlgebra.ofCoeff (x.coeff.mapRange (fun a => a / 2) (by decide)),?_⟩
  ext g
  have he : (x.coeff g : ZMod 2) = 0 := by rw [← coeff_modTwo,h];rfl
  have hd : (2 : ℤ) ∣ x.coeff g := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp he
  change x.coeff g = (2 : ℕ) • ((x.coeff.mapRange (fun a => a / 2) (by decide)) g)
  rw [Finsupp.mapRange_apply,nsmul_eq_mul]
  exact (Int.mul_ediv_cancel' hd).symm

theorem separated {T : Type} (P : T → Prop) (f : T → ℤ)
    (h : ∀ x, P x → ∃ y, P y ∧ f x = 2 * f y) :
    ∀ x, P x → f x = 0 := by
  suffices ∀ n : ℕ, ∀ x, (f x).natAbs ≤ n → P x → f x = 0 from
    fun x => this _ x le_rfl
  intro n
  induction n with
  | zero => intro x hx _;omega
  | succ n ih =>
    intro x hx hp
    obtain ⟨y,hy,he⟩ := h x hp
    have := ih y (by omega) hy
    omega

end Parafree.Pro.Integral

end

/-!
## An integral intersection criterion detected by reduction modulo two
-/

noncomputable section

namespace Parafree.Pro.Integral

open Fractions Relative Translate Induce
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {e : G →* P α} {M : Model G 2}
  {H A C : Subgroup G} {n : ℕ} {b : Fin n → G}

theorem reduce_mem {x : ℤ[G]} (h : x ∈ ideal ℤ H) : modTwo G x ∈ ideal (ZMod 2) H := by
  induction h using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨g,hg,rfl⟩ := hv
    rw [modTwo_diff];exact mem_ideal _ hg
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add v w _ _ ih ik => rw [map_add];exact Submodule.add_mem _ ih ik
  | smul r v _ ih => rw [smul_eq_mul,map_mul];exact ideal_mul _ _ ih

theorem lift_mem {x : (ZMod 2)[G]} (h : x ∈ ideal (ZMod 2) H) :
    ∃ y ∈ ideal ℤ H, modTwo G y = x := by
  induction h using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨g,hg,rfl⟩ := hv
    exact ⟨_,mem_ideal ℤ hg,modTwo_diff _⟩
  | zero => exact ⟨0,Submodule.zero_mem _,map_zero _⟩
  | add v w _ _ ih ik =>
    obtain ⟨a,ha,rfl⟩ := ih
    obtain ⟨b,hb,rfl⟩ := ik
    exact ⟨a+b,Submodule.add_mem _ ha hb,map_add _ _ _⟩
  | smul r v _ ih =>
    obtain ⟨a,ha,rfl⟩ := ih
    obtain ⟨t,rfl⟩ := modTwo_surj G r
    exact ⟨t*a,ideal_mul _ _ ha,map_mul _ _ _⟩

theorem saturated {x : ℤ[G]} (h : (2 : ℕ) • x ∈ ideal ℤ H) : x ∈ ideal ℤ H := by
  rw [mem_ideal_iff,map_nsmul] at h
  rw [mem_ideal_iff]
  exact nsmul_right_injective (by decide : (2 : ℕ) ≠ 0) (h.trans (smul_zero _).symm)

theorem intersection (i : C ≤ H) (j : C ≤ A)
    (h : ideal (ZMod 2) H ⊓ ideal (ZMod 2) A ≤ ideal (ZMod 2) C) :
    ideal ℤ H ⊓ ideal ℤ A ≤ ideal ℤ C := by
  intro x hx
  rw [mem_ideal_iff]
  ext g
  let T (v : ℤ[G]) := v ∈ ideal ℤ H ⊓ ideal ℤ A
  refine separated T (fun v => Relative.proj ℤ C v g) ?_ x hx
  intro v hv
  obtain ⟨a,ha,he⟩ := lift_mem (h ⟨reduce_mem hv.1,reduce_mem hv.2⟩)
  obtain ⟨w,hw⟩ := divide (x := v-a) (by rw [map_sub,he,sub_self])
  have hw' : T w := by
    constructor
    · exact saturated (hw ▸ (ideal ℤ H).sub_mem hv.1 (ideal_le ℤ i ha))
    exact saturated (hw ▸ (ideal ℤ A).sub_mem hv.2 (ideal_le ℤ j ha))
  refine ⟨w,hw',?_⟩
  have eq := congrArg (Relative.proj ℤ C) hw
  rw [map_sub,Relative.proj_zero ℤ ha,sub_zero,map_nsmul] at eq
  change Relative.proj ℤ C v g = 2 * Relative.proj ℤ C w g
  rw [eq,Finsupp.smul_apply,nsmul_eq_mul]
  rfl

end Parafree.Pro.Integral

end

/-!
## Transferring stabilization of kernels to the integers
-/

noncomputable section

namespace Parafree.Pro.Integral

open Fractions Relative Translate Induce
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {e : G →* P α} {M : Model G 2}
  {H A C : Subgroup G} {n : ℕ} {b : Fin n → G}

variable {k : Type} [CommRing k]

theorem intersection_of_J (i : C ≤ H) (h : J k H b ≤ J k C b) :
    ideal k H ⊓ ideal k (C ⊔ Subgroup.closure (Set.range b)) ≤ ideal k C := by
  rw [ideal_sup,← weight_range]
  intro x hx
  obtain ⟨r,hr,_,⟨v,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hx.2
  have he : weight k b v ∈ ideal k H := by
    have := (ideal k H).sub_mem hx.1 (ideal_le k i hr)
    rwa [add_sub_cancel_left] at this
  exact (ideal k C).add_mem hr (mem_J.mp (h (mem_J.mpr he)))

theorem transfer_J (i : C ≤ H) (h : J (ZMod 2) H b ≤ J (ZMod 2) C b) :
    J ℤ H b = J ℤ C b := by
  apply le_antisymm _ (J_mono ℤ b i)
  intro x hx
  rw [mem_J]
  refine intersection i le_sup_left (intersection_of_J i h) ⟨hx,?_⟩
  apply ideal_le ℤ le_sup_right
  rw [← weight_range]
  exact ⟨x,rfl⟩

end Parafree.Pro.Integral

end

/-!
## Every integral relation on the derivative basis is zero modulo two
-/

noncomputable section

namespace Parafree.Pro.Integral

open Fractions Relative Translate Induce Frame
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {e : G →* P α} {M : Model G 2}
  {H A C : Subgroup G} {X S : Set G} {n : ℕ} {b : Fin n → G}

open Finsupp

def boundary {ι : Type} (u : ι → G) : (ι →₀ ℤ[G]) →ₗ[ℤ[G]] ℤ[G] :=
  linearCombination ℤ[G] (fun i => difference ℤ (u i))

theorem boundary_single {ι : Type} (u : ι → G) (i : ι) (r : ℤ[G]) :
    boundary u (single i r) = r * difference ℤ (u i) :=
  linearCombination_single _ _ _

theorem top_mem {ι : Type} (u : ι → G) (v : ι →₀ ℤ[G]) :
    boundary u v ∈ ideal ℤ (⊤ : Subgroup G) := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add v w hv hw => rw [map_add]; exact Submodule.add_mem _ hv hw
  | single i r =>
    rw [boundary_single]
    exact ideal_mul ℤ _ (mem_ideal ℤ (Subgroup.mem_top _))

def reduced {ι : Type} (u : ι → G) : (ι →₀ ℤ[G]) →+ ideal (ZMod 2) (⊤ : Subgroup G) :=
  AddMonoidHom.mk' (fun v => ⟨modTwo G (boundary u v),reduce_mem (top_mem u v)⟩)
    (fun x y => Subtype.ext (by
      change modTwo G (boundary u (x+y)) = modTwo G (boundary u x) + modTwo G (boundary u y)
      rw [map_add,map_add]))

theorem reduced_single {ι : Type} (u : ι → G) (i : ι) (r : ℤ[G]) :
    reduced u (single i r) = modTwo G r • Derivative.δ 2 (u i) := by
  apply Subtype.ext
  change modTwo G (boundary u (single i r)) = modTwo G r * difference (ZMod 2) (u i)
  rw [boundary_single,map_mul,modTwo_diff]

theorem even_relation (hb : BasisOn M X) (v : X →₀ ℤ[G])
    (h : boundary (fun x : X => x.val) v = 0) (i : X) : modTwo G (v i) = 0 := by
  classical
  obtain ⟨c,hc,he⟩ := hb.interpolate (fun j => if i = j then 1 else 0)
  obtain ⟨f,hf⟩ := Derivative.factor M ⊤ (d := fun g => c g.val) (fun x y => hc _ _)
  let u := fun x : X => x.val
  have hh (w : X →₀ ℤ[G]) : f (reduced u w) = M.ρ (modTwo G (w i)) := by
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [map_add,map_add,hx,hy,Finsupp.add_apply,map_add,map_add]
    | single j r =>
      have hd : f (Derivative.δ 2 (u j)) = c j.val := hf ⟨j.val,Subgroup.mem_top _⟩
      rw [reduced_single,map_smulₛₗ,hd,he,smul_eq_mul]
      by_cases hj : i = j
      · subst j; simp
      simp [hj]
  have hz : reduced u v = 0 := by
    apply Subtype.ext
    change modTwo G (boundary u v) = 0
    rw [show boundary u v = 0 from h,map_zero]
  apply M.faithful
  rw [← hh,hz,map_zero,map_zero]

end Parafree.Pro.Integral

end

/-!
## Independence of the integral differences at the first stage
-/

noncomputable section

namespace Parafree.Pro.Integral

open Fractions Relative Translate Induce Frame
open scoped MonoidAlgebra

variable {α G : Type} [Group G] {e : G →* P α} {M : Model G 2}
  {H A C : Subgroup G} {X S : Set G} {n : ℕ} {b : Fin n → G}

open Finsupp

theorem cancel_two {x : ℤ[G]} (h : (2 : ℕ) • x = 0) : x = 0 := by
  ext g
  have he : (2 : ℕ) • x.coeff g = 0 := congrArg (fun z : ℤ[G] => z.coeff g) h
  exact nsmul_right_injective (by decide : (2 : ℕ) ≠ 0) (he.trans (smul_zero _).symm)

theorem fg_divide {ι : Type} (x : ι →₀ ℤ[G]) (h : ∀ i, modTwo G (x i) = 0) :
    ∃ y : ι →₀ ℤ[G], x = (2 : ℕ) • y := by
  choose v hv using fun i => divide (h i)
  have hz : {i | v i ≠ 0}.Finite := by
    refine x.support.finite_toSet.subset ?_
    intro i hi
    rw [Finset.mem_coe,Finsupp.mem_support_iff,hv]
    exact fun he => hi (cancel_two he)
  exact ⟨Finsupp.ofSupportFinite v hz,Finsupp.ext (fun i => hv i)⟩

theorem basis_injective (hb : BasisOn M X) :
    Function.Injective (boundary (fun x : X => x.val)) := by
  rw [injective_iff_map_eq_zero]
  let u := fun x : X => x.val
  intro v hv
  apply Finsupp.ext
  intro i
  ext g
  let T (x : X →₀ ℤ[G]) := boundary u x = 0
  refine separated T (fun x => (x i).coeff g) ?_ v hv
  intro x hx
  obtain ⟨y,hy⟩ := fg_divide x (even_relation hb x hx)
  have hz : T y := by
    change boundary u x = 0 at hx
    rw [hy,map_nsmul] at hx
    exact cancel_two hx
  refine ⟨y,hz,?_⟩
  rw [hy]
  change (2 : ℕ) • (y i).coeff g = 2 * (y i).coeff g
  rw [nsmul_eq_mul]
  rfl

end Parafree.Pro.Integral

end
