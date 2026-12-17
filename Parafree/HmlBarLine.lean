module

public import Parafree.HmlBarSymbol
public import Parafree.HmlBarCycles
public import Parafree.Torus
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The line associated to an integral character
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Delta Finsupp groupHomology
open scoped Classical

variable {G : Type} [CommGroup G] {χ : G →* Multiplicative ℤ} (s : Splitting χ)
  (L : Type) [AddCommGroup L] {n : ℕ}

def subtract (M : Rep.{0} ℤ G) (t : G) : M ⟶ M :=
  let _ : Module ℤ M := M.hV2
  Rep.ofHom ⟨M.ρ t⁻¹ - LinearMap.id,fun g => by
    apply LinearMap.ext
    intro x
    change M.ρ t⁻¹ (M.ρ g x) - M.ρ g x = M.ρ g (M.ρ t⁻¹ x - x)
    rw [map_sub,← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,mul_comm]⟩

theorem subtract_eval (M : Rep.{0} ℤ G) (t : G) (m : M) :
    (subtract M t).hom m = M.ρ t⁻¹ m - m := rfl

@[ext] structure Pos (χ : G →* Multiplicative ℤ) where
  z : ℤ

instance : MulAction G (Pos χ) where
  smul g x := ⟨(χ g).toAdd + x.z⟩
  one_smul x := Pos.ext (by change (χ 1).toAdd + x.z = x.z;simp)
  mul_smul g h x := Pos.ext (by
    change (χ (g*h)).toAdd + x.z = (χ g).toAdd + ((χ h).toAdd+x.z)
    simp [add_assoc])

theorem translate (k : ℤ) : s.t⁻¹ • (⟨k⟩ : Pos χ) = ⟨k-1⟩ := by
  apply Pos.ext
  change (χ s.t⁻¹).toAdd + k = k-1
  rw [map_inv,toAdd_inv,s.ht]
  omega

def retract (s : Splitting χ) : G →* χ.ker :=
  MonoidHom.mk' s.part fun x y => by
    apply Subtype.ext
    change x*y*(s.t ^ (χ (x*y)).toAdd)⁻¹ =
      x*(s.t ^ (χ x).toAdd)⁻¹ * (y*(s.t ^ (χ y).toAdd)⁻¹)
    rw [map_mul,toAdd_mul,zpow_add,mul_inv_rev]
    ac_rfl

theorem retract_id : (retract s).comp χ.ker.subtype = MonoidHom.id χ.ker :=
  MonoidHom.ext s.part_kernel

abbrev Shift (χ : G →* Multiplicative ℤ) (L : Type) [AddCommGroup L] :=
  Perm (Pos χ) (Tr G L)

abbrev piece (χ : G →* Multiplicative ℤ) (L : Type) [AddCommGroup L] (k : ℤ) :
    L →+ Shift χ L :=
  (atom (⟨k⟩ : Pos χ) (Tr G L)).toAddMonoidHom

theorem translated (k : ℤ) (l : L) :
    (Shift χ L).ρ s.t⁻¹ (piece χ L k l) = piece χ L (k-1) l := by
  have hh := atom_action s.t⁻¹ (⟨k⟩ : Pos χ) (Tr G L) l
  rw [translate s] at hh
  exact hh

theorem shift_span {P : Shift χ L → Prop} (zero : P 0) (plus : ∀ a b, P a → P b → P (a+b))
    (h : ∀ (k : ℤ) (l : L), P (piece χ L k l)) (v : Shift χ L) : P v :=
  perm_span (Tr G L) (P := P) zero plus (fun (x : Pos χ) l => h x.z l) v

end Parafree.Adic.Bar

end

/-!
## A finitely supported translation-invariant family is zero
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Delta Finsupp groupHomology
open scoped Classical

variable {G : Type} [CommGroup G] {χ : G →* Multiplicative ℤ} (s : Splitting χ)
  (L : Type) [AddCommGroup L] {n : ℕ}

theorem integer_constant {α : Type} (f : ℤ → α) (h : ∀ i, f (i+1) = f i) (j : ℤ) :
    f j = f 0 := by
  induction j using Int.induction_on with
  | zero => rfl
  | succ k ih => exact (h _).trans ih
  | pred k ih =>
    have hh := h (-(k : ℤ)-1)
    rw [sub_add_cancel] at hh
    exact hh.symm.trans ih

def coords (χ : G →* Multiplicative ℤ) : Shift χ L →+ (ℤ →₀ L) :=
  (onAtoms (Tr G L) (fun x : Pos χ => Finsupp.singleAddHom x.z)).toAddMonoidHom

theorem coords_piece (k : ℤ) (l : L) : coords L χ (piece χ L k l) = single k l :=
  on_atom (Tr G L) (fun x : Pos χ => Finsupp.singleAddHom x.z) ⟨k⟩ l

theorem reconstruct (v : Shift χ L) :
    Finsupp.liftAddHom (piece χ L) (coords L χ v) = v := by
  refine shift_span L (P := fun w => Finsupp.liftAddHom (piece χ L) (coords L χ w) = w)
    (by simp) (fun _ _ h h' => by rw [map_add,map_add,h,h']) ?_ v
  intro k l
  rw [coords_piece,Finsupp.liftAddHom_apply_single]

theorem coords_shift (v : Shift χ L) (i : ℤ) :
    coords L χ ((Shift χ L).ρ s.t⁻¹ v) i = coords L χ v (i+1) := by
  refine shift_span L (P := fun w =>
    coords L χ ((Shift χ L).ρ s.t⁻¹ w) i = coords L χ w (i+1)) (by simp)
    (fun _ _ h h' => by simp only [map_add (coords L χ),map_add ((Shift χ L).ρ s.t⁻¹),Finsupp.add_apply,h,h']) ?_ v
  intro k l
  rw [translated,coords_piece,coords_piece,Finsupp.single_apply,Finsupp.single_apply]
  split <;> split <;> first | rfl | omega

theorem shift_injective : Function.Injective (subtract (Shift χ L) s.t).hom := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have he : (Shift χ L).ρ s.t⁻¹ x = x := sub_eq_zero.mp hx
  have hh (i : ℤ) : coords L χ x (i+1) = coords L χ x i :=
    (coords_shift s L x i).symm.trans (congrArg (fun w : Shift χ L => coords L χ w i) he)
  obtain ⟨k,hk⟩ := (coords L χ x).support.finite_toSet.exists_notMem
  have hz : coords L χ x = 0 := by
    ext i
    exact (integer_constant _ hh i).trans ((integer_constant _ hh k).symm.trans
      (Finsupp.notMem_support_iff.mp hk))
  have hr := reconstruct L x
  rw [hz,map_zero] at hr
  exact hr.symm

end Parafree.Adic.Bar

end

/-!
## The infinite cyclic coefficient sequence
-/

noncomputable section

namespace Parafree.Adic.Bar

open CategoryTheory CategoryTheory.Limits Delta Finsupp groupHomology
open scoped Classical

variable {G : Type} [CommGroup G] {χ : G →* Multiplicative ℤ} (s : Splitting χ)
  (L : Type) [AddCommGroup L] {n : ℕ}

abbrev drop (χ : G →* Multiplicative ℤ) (L : Type) [AddCommGroup L] :
    Shift χ L ⟶ Tr G L := augment (Pos χ) (Tr G L)

theorem drop_eval (k : ℤ) (l : L) : (drop χ L).hom (piece χ L k l) = l :=
  atom_augment _ _ _

def lineSeq : ShortComplex (Rep.{0} ℤ G) :=
  ShortComplex.mk (subtract (Shift χ L) s.t) (drop χ L) (by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    change (drop χ L).hom ((subtract (Shift χ L) s.t).hom v) = 0
    rw [subtract_eval,map_sub,Rep.hom_comm_apply,sub_eq_zero]
    rfl)

theorem line_exact : (lineSeq s L).ShortExact := by
  refine { exact := (Pro.Dimension.exact_at _).mpr ?_
           mono_f := (Rep.mono_iff_injective _).mpr (shift_injective s L)
           epi_g := (Rep.epi_iff_surjective _).mpr (fun l => ⟨_,drop_eval L 0 l⟩) }
  let f := (subtract (Shift χ L) s.t).hom.toLinearMap
  let g := (drop χ L).hom.toLinearMap
  let p := LinearMap.range f
  let e := p.mkQ
  have hj (k : ℤ) (l : L) : e (piece χ L k l) = e (piece χ L 0 l) := by
    refine integer_constant (fun j => e (piece χ L j l)) (fun i => ?_) k
    apply eq_of_sub_eq_zero
    rw [← map_sub]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    refine ⟨-piece χ L (i+1) l,?_⟩
    rw [map_neg]
    change -( (subtract (Shift χ L) s.t).hom (piece χ L (i+1) l)) = _
    rw [subtract_eval,translated,add_sub_cancel_right,neg_sub]
  have he (v : Shift χ L) : e v = e (piece χ L 0 (g v)) := by
    refine shift_span L (P := fun w => e w = e (piece χ L 0 (g w))) (by simp)
      (fun _ _ h h' => by rw [map_add,map_add,map_add,map_add,h,h']) ?_ v
    intro k l
    rw [show g (piece χ L k l) = l from drop_eval L k l,hj]
  intro v
  change g v = 0 ↔ v ∈ Set.range f
  constructor
  · intro hv
    have hh := he v
    rw [hv,map_zero,map_zero] at hh
    exact (Submodule.Quotient.mk_eq_zero p).mp hh
  · rintro ⟨w,rfl⟩
    exact DFunLike.congr_fun (congrArg (fun u => (Rep.Hom.hom u).toLinearMap)
      (lineSeq s L).zero) w

end Parafree.Adic.Bar

end
