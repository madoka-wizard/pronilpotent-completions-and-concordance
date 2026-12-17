module

public import Parafree.TruncatedFamily
import Lean.Elab.Tactic.Omega

/-!
# Elimination of the fixed vertex and recovery of all full coefficients
-/

@[expose] public section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}

variable {P : System T M} {m : ℕ} {a b g t : G} {x y : M.D}

variable {A : Family M.act} {L : Window P m}

namespace Prepared

variable (R : Prepared L A)

open MulAction
variable {g₁ g₂ : L.W.char.ker} {v : R.cocycle.Vertex}

theorem right_detect (hx : x ∈ hull M.act ⊤)
    (hz : ∀ t g, g ∈ T.H m → P.part false m g (x * M.act (R.r t)⁻¹) = 0) : x = 0 := by
  by_contra hn
  obtain ⟨a,ha⟩ := P.detect false m hx hn
  obtain ⟨t,g,hg,rfl⟩ := R.reps a
  have he := hz t g hg
  rw [P.part_right,inv_inv] at he
  exact mul_ne_zero ha (act_ne_zero M.act _) he

theorem fixed_transfer
    (hg : g₁ ∈ stabilizer L.W.char.ker v) (hh : g₂ ∈ stabilizer L.W.char.ker v)
    (hx : Poly M.act (T.N m) L.W.kernel x) (hy : Poly M.act (T.N m) L.W.kernel y)
    (he : x*(M.act g₁.val.val - 1) = y*(M.act g₂.val.val - 1)) (i : A.I) :
    x * A.val i g₁.val.val = y * A.val i g₂.val.val := by
  have h₁ := System.poly_global hx
  have h₂ := System.poly_global hy
  apply sub_eq_zero.mp
  apply R.right_detect (sub_mem (mul_mem h₁ (A.mem _ _)) (mul_mem h₂ (A.mem _ _)))
  intro t
  rw [sub_mul,mul_assoc,mul_assoc y]
  have hx' := (R.ready i g₁.val.val t).mul hx
  have hy' := (R.ready i g₂.val.val t).mul hy
  apply L.two_signs (hx'.sub hy')
  intro s g hmem hw
  let z : Index L A := (i,t,s)
  have hc := (R.fixed_cut hg z).poly (R.entry_mem _ _) hx
  have hd := (R.fixed_cut hh z).poly (R.entry_mem _ _) hy
  have hu := hc.sub hx'.1 hy'.1 hd
  rw [← mul_assoc x (M.act _ - 1),← mul_assoc y (M.act _ - 1),he,sub_self] at hu
  exact hu.zero hmem hw

theorem difference (g : L.W.char.ker) :
    Poly M.act (T.N m) L.W.kernel (M.act g.val.val - 1) := by
  rw [sub_eq_add_neg]
  exact .add (.act (mem_kernel g)) (Poly.scalar (one_mem _)).neg

theorem nonzero (g : L.W.char.ker) (hg : g ≠ 1) : M.act g.val.val - 1 ≠ 0 := by
  let _ : Fact p.Prime := ⟨P.prime⟩
  intro he
  have hh : regular G p g.val.val = regular G p 1 := M.faithful
    ((sub_eq_zero.mp he).trans (by rw [map_one,map_one]))
  exact hg (Subtype.ext (Subtype.ext (MonoidAlgebra.of_injective hh)))

theorem fixed_commute
    (hg : g₁ ∈ stabilizer L.W.char.ker v) (hh : g₂ ∈ stabilizer L.W.char.ker v)
    (h₁ : g₁ ≠ 1) (h₂ : g₂ ≠ 1) : Commute g₁ g₂ := by
  have hne := nonzero g₁ h₁
  have ho := poly_ore L.W.kernel (P.ind (i := m) le_rfl) (T.virtAb m)
  obtain ⟨x,hx,hx',y,hy,he⟩ := ho _ (difference g₁) _ (difference g₂) (nonzero g₂ h₂)
  have hy' : y ≠ 0 := by
    intro hy
    rw [hy,zero_mul] at he
    exact mul_ne_zero hx' hne he
  have hcomm : Commute g₁.val.val g₂.val.val := by
    apply A.detects
    intro i
    apply mul_left_cancel₀ hy'
    rw [← mul_assoc,← mul_assoc,← he,mul_inv_cancel_right₀ hne]
    exact (R.fixed_transfer hg hh hx hy he i).symm
  exact Subtype.ext (Subtype.ext hcomm)

end Prepared

end Parafree.Fractions
