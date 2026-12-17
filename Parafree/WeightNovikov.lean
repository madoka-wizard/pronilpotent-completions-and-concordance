module

public import Parafree.WeightRecurrence
import Lean.Elab.Tactic.Omega

/-!
# Normalized coefficients in the division closure and in the group ring of the kernel
-/

@[expose] public section

noncomputable section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}
  {P : System T M} {m : ℕ} {L : Window P m} {A : Family M.act} {x y : M.D}

namespace Window

variable (L : Window P m) (s : Bool)

abbrev DK (L : Window P m) := hull M.act L.W.kernel
abbrev DH (_L : Window P m) := hull M.act (T.H m)

def coeff (x : M.D) (n : ℤ) : M.D :=
  L.block s x (orient s n) * M.act (L.t^n)⁻¹

theorem coeff_mem (n : ℤ) (hx : x ∈ L.DH) : L.coeff s x n ∈ L.DK := by
  have he := (L.axis s).norm_coeff (L.axis_mem hx) (Subgroup.mem_top (L.power n))
  rw [L.power_degree] at he
  have hh := (L.axis s).take_into (mul_mem (L.axis_mem hx)
    (in_hull (Subgroup.mem_top (L.power n)⁻¹)))
  rw [he,L.kernel_field] at hh
  exact hh

theorem coeff_zero (n : ℤ) : L.coeff s 0 n = 0 := by
  rw [coeff,block_zero,zero_mul]

theorem coeff_add (n : ℤ) (hx : x ∈ L.DH) (hy : y ∈ L.DH) :
    L.coeff s (x+y) n = L.coeff s x n + L.coeff s y n := by
  rw [coeff,L.block_add s _ hx hy,add_mul];rfl

theorem coeff_scalar (n : ℤ) (hx : x ∈ L.DH) (hy : y ∈ L.DK) :
    L.coeff s (y*x) n = y*L.coeff s x n := by
  rw [coeff,L.block_scalar s _ hx hy,mul_assoc];rfl

theorem coeff_ext (hx : x ∈ L.DH) (h : ∀ n, L.coeff s x n = 0) : x = 0 := by
  apply L.block_injective s hx
  intro n
  have he := h (orient s n)
  rw [coeff,orient_invol] at he
  exact (mul_eq_zero.mp he).resolve_right (act_ne_zero _ _)

theorem coeff_lower (x : M.D) : ∃ d, ∀ n : ℤ, orient s n < d → L.coeff s x n = 0 := by
  obtain ⟨b,hb⟩ := L.block_below s x
  exact ⟨b,fun n h => by rw [coeff,hb _ h,zero_mul]⟩

theorem coeff_integral (hx : L.Ready x) (hi : x ∈ P.ring 0 m) (n : ℤ) :
    L.coeff s (L.core x) n ∈ (M.on L.W.kernel).range := by
  obtain ⟨F,hF,h⟩ := L.pieces s hx (orient s n)
  rw [coeff,(L.block_piece s hx _).unique h,Finset.sum_mul]
  have hi' : x*M.act (L.t^n)⁻¹ ∈ P.ring 0 m :=
    mul_mem hi (P.ring_act m (by rw [T.start];exact Subgroup.mem_top _))
  refine sum_mem fun a ha => ?_
  obtain ⟨ha',he⟩ := hF a ha
  have hw : L.W.val a = n := orient_inj s he
  have hk : a*(L.t^n)⁻¹ ∈ L.W.kernel :=
    ⟨(T.H m).mul_mem ha' ((T.H m).inv_mem (L.power n).property),by
      erw [L.W.diff ha' (L.power n).property,hw,L.value_power,sub_self]⟩
  have hm := P.part_integral s L.W.le_kernel hk hi'
  rwa [P.part_right,mul_inv_cancel_right] at hm

def toKernel : L.W.char.ker ≃* L.W.kernel where
  toFun g := ⟨g.val.val,g.val.property,(L.ker_eq g.val).mp g.property⟩
  invFun g := ⟨⟨g.val,g.property.1⟩,(L.ker_eq _).mpr g.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def embed : GroupRing L.W.char.ker p →+* L.DK :=
  ((M.on L.W.kernel).codRestrict L.DK.toSubring
    (M.on_mem_hull _ P.prime)).comp (push p L.toKernel.toMonoidHom)

theorem embed_faithful : Function.Injective L.embed :=
  fun _ _ h => push_inj (p := p) L.toKernel.toMonoidHom L.toKernel.injective (M.on_inj _ (congrArg Subtype.val h))

theorem embed_regular (g : L.W.char.ker) :
    (L.embed (regular _ p g)).val = M.act g.val.val := by
  change M.on L.W.kernel (push p L.toKernel.toMonoidHom (regular _ p g)) = _
  rw [push_reg,M.on_reg];rfl

theorem embed_coeff (hx : L.Ready x) (hi : x ∈ P.ring 0 m) (n : ℤ) :
    ∃ a, (L.embed a).val = L.coeff s (L.core x) n := by
  obtain ⟨b,hb⟩ := L.coeff_integral s hx hi n
  have he : push p L.toKernel.toMonoidHom (push p L.toKernel.symm.toMonoidHom b) = b := by
    clear hb
    induction b using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y h k => rw [map_add,map_add,h,k]
    | single g a => simp [push]
  refine ⟨push p L.toKernel.symm.toMonoidHom b,?_⟩
  change M.on L.W.kernel (push p L.toKernel.toMonoidHom _) = _
  rwa [he]

end Window

end Parafree.Fractions
