module

public import Parafree.CutGraph
import Lean.Elab.Tactic.Omega

/-!
# Equivariance over the degree-zero crossed product
-/

@[expose] public section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}

variable {P : System T M} {m : ℕ} {a b g t : G} {x y : M.D}

namespace Window

variable (L : Window P m) (s : Bool)

variable {L s} {u v z : M.D}

theorem Cut.scalar (hx : x ∈ hull M.act ⊤) (hz : z ∈ hull M.act (T.N m))
    (h : L.Cut s x u) : L.Cut s (z*x) (z*u) := by
  refine ⟨h.1.smul hz,fun g hg => ?_⟩
  rw [P.part_scalar s g (System.poly_global h.1) hz,h.2 _ hg,P.part_scalar s g hx hz]
  split <;> simp

theorem signed_zero (s : Bool) (ht : t ∈ L.W.kernel) : (L.w s).val t = 0 := by
  have he : L.W.val t = 0 := ht.2
  simp [w,Weight.signed,he]

theorem Cut.left (hx : x ∈ hull M.act ⊤) (ht : t ∈ L.W.kernel) (h : L.Cut s x u) :
    L.Cut s (M.act t*x) (M.act t*u) := by
  have hu := L.W.kernel_le ht
  refine ⟨h.1.left hu,fun g hg => ?_⟩
  have hh := (T.H m).mul_mem ((T.H m).inv_mem hu) hg
  rw [P.part_left s g hu (System.poly_global h.1),h.2 _ hh,P.part_left s g hu hx,
    (L.w s).mul _ ((T.H m).inv_mem hu) _ hg,signed_zero s (L.W.kernel.inv_mem ht),zero_add]
  split <;> simp

theorem Cut.poly (hx : x ∈ hull M.act ⊤) (hz : Poly M.act (T.N m) L.W.kernel z)
    (h : L.Cut s x u) : L.Cut s (z*x) (z*u) := by
  induction hz with
  | zero =>
    rw [zero_mul,zero_mul]
    exact ⟨.zero,fun g _ => by rw [P.part_zero];simp⟩
  | single ht ha =>
    rw [mul_assoc,mul_assoc]
    exact (h.left hx ht).scalar (mul_mem (System.act_all _ _) hx) ha
  | add h₁ h₂ ih ih' =>
    rw [add_mul,add_mul]
    exact ih.add (mul_mem (System.poly_global h₁) hx) (mul_mem (System.poly_global h₂) hx) ih'

theorem Ready.add (h : L.Ready x) (k : L.Ready y) : L.Ready (x+y) :=
  ⟨add_mem h.1 k.1,by rw [add_mul];exact h.2.add k.2⟩

theorem Ready.sub (h : L.Ready x) (k : L.Ready y) : L.Ready (x-y) :=
  ⟨sub_mem h.1 k.1,by rw [sub_mul,sub_eq_add_neg];exact h.2.add k.2.neg⟩

theorem Ready.mul {J : Subgroup G} (h : L.Ready x) (hz : Poly M.act (T.N m) J z) :
    L.Ready (z*x) :=
  ⟨mul_mem (System.poly_global hz) h.1,by rw [mul_assoc];exact (hz.mono le_top).mul h.2⟩

theorem Ready.left (h : L.Ready x) (t : G) : L.Ready (M.act t*x) :=
  h.mul (Poly.act (Subgroup.mem_top t))

end Window

end Parafree.Fractions
