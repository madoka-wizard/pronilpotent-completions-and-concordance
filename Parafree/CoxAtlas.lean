module

public import Parafree.CoxGlue
public import Parafree.Wreath
import Lean.Elab.Tactic.Omega

/-!
# Finite-state products and their restriction to the kernel
-/

@[expose] public section

noncomputable section

namespace Parafree.Special.Graph

open scoped Classical

universe u v w

variable {S : Type u} (R : Graph S)


structure Travel (G : Type v) [Group G] (Q : Type w) [Group Q] where
  state : G →* Q
  run : Q → G → R.Cox
  mul : ∀ q a b, run q (a*b) = run q a * run (q * state a) b

namespace Travel

variable {R} {G : Type v} [Group G] {Q : Type w} [Group Q]

variable (f : R.Travel G Q) {x y : R.Cox} {D : Set S} {g h : G} {q : Q}


@[simp] theorem one (q : Q) : f.run q 1 = 1 := by
  have he := f.mul q 1 1
  rw [map_one,mul_one,mul_one] at he
  exact mul_left_cancel (show f.run q 1 * f.run q 1 = f.run q 1 * 1 from
    he.symm.trans (mul_one _).symm)

theorem inv (q : Q) (g : G) : f.run (q * f.state g) g⁻¹ = (f.run q g)⁻¹ := by
  have he := f.mul q g g⁻¹
  rw [mul_inv_cancel,f.one] at he
  exact eq_inv_of_mul_eq_one_right he.symm

theorem diff (h : G) (hg : f.state g = f.state h) (q : Q) :
    f.run q (g*h⁻¹) = f.run q g * (f.run q h)⁻¹ := by rw [f.mul,hg,f.inv]

def kernel (q : Q) : f.state.ker →* R.Cox where
  toFun g := f.run q g.val
  map_one' := f.one q
  map_mul' := by
    intro g h
    change f.run q (g.val*h.val) = f.run q g.val * f.run q h.val
    rw [f.mul,MonoidHom.mem_ker.mp g.property,mul_one]

theorem kernel_inj (h : Function.Injective (f.run q)) : Function.Injective (f.kernel q) :=
  h.comp f.state.ker.subtype_injective

def byWreath (k : G →* R.Cox ≀ᵣ Q) : R.Travel G Q where
  state := RegularWreathProduct.rightHom.comp k
  run q g := (k g).left q⁻¹
  mul := by
    intro r a b
    rw [map_mul,RegularWreathProduct.mul_left,Pi.mul_apply,mul_inv_rev]
    rfl

theorem shift (q : Q) (a b : G) (x : R.Cox) :
    f.run q (a*b) * x = f.run q a * (f.run (q*f.state a) b * x) := by
  rw [f.mul,mul_assoc]

end Travel

end Parafree.Special.Graph

end

/-!
## Transferring bounded neighbourhoods by a finite list of offsets
-/

noncomputable section

namespace Parafree.Special.Graph.Travel

open scoped Classical

universe u v w

variable {S : Type u} {R : Graph S} {G : Type v} [Group G] {Q : Type w} [Group Q]
variable (f : R.Travel G Q) {x y : R.Cox} {D : Set S} {g h : G} {q : Q}


def sheet {B : Type v} [Group B] (q : Q) (i : B →* G) (a : G) : Set R.Cox :=
  Set.range fun b => f.run q (a * i b)

theorem at_one {B : Type v} [Group B] (q : Q) (i : B →* G) (a : G) :
    f.run q a ∈ f.sheet q i a := ⟨1,by simp only [map_one,mul_one]⟩

theorem finite_offsets [Finite Q] [Finite S] {B : Type v} [Group B]
    (q : Q) (i : B →* G) (a : G) (t : R.Cox) (D : Set S)
    (ht : ∀ b, f.state (i b) = 1 → f.run q (i b) * t ∈ R.residue t D →
      ∃ c, i b * a = a * i c) (n : ℕ) :
    ∃ j, ∀ p ∈ R.residue t D, R.Near (f.sheet q i 1) n p → R.Near (f.sheet q i a) j p := by
  let _ := (finite_ball (1 : R.Cox) n).to_subtype
  let F := Q × ↥(R.ball 1 n)
  let valid := fun (e : F) (b : B) => f.state (i b) = e.1 ∧
    f.run q (i b) * e.2.val ∈ R.residue t D
  let I := {e : F // ∃ b, valid e b}
  choose b₀ hb₀ using (show ∀ z : I, ∃ b, valid z.val b from fun z => z.property)
  obtain ⟨j,hj⟩ := uniform (fun z : I => R.gap (f.run q (i (b₀ z)) * z.val.2.val) (f.run q a))
  refine ⟨j,?_⟩
  rintro p hp ⟨_,⟨b,rfl⟩,hd⟩
  simp only [one_mul] at hd
  let e := (f.run q (i b))⁻¹*p
  have he : f.run q (i b) * e = p := mul_inv_cancel_left _ _
  have he' : e ∈ R.ball 1 n := by
    rw [mem_ball,← gap_left (f.run q (i b)),he,mul_one,R.gap_comm]
    exact hd
  let z : I := ⟨⟨f.state (i b),⟨e,he'⟩⟩,b,rfl,he.symm ▸ hp⟩
  let v := b₀ z
  have hv : f.state (i v) = f.state (i b) := (hb₀ z).1
  have hm : f.run q (i v) * e ∈ R.residue t D := (hb₀ z).2
  let d := b * v⁻¹
  have h₁ : f.state (i d) = 1 := by
    rw [show i d = i b * (i v)⁻¹ by rw [← map_inv,← map_mul],map_mul,map_inv,hv,mul_inv_cancel]
  let r := f.run q (i d)
  have h₂ : r * (f.run q (i v) * e) = p := by
    have hu : i d = i b * (i v)⁻¹ := by rw [← map_inv,← map_mul]
    rw [show r = _ from (congrArg (f.run q) hu).trans (f.diff (i v) hv.symm q)]
    rw [mul_assoc,inv_mul_cancel_left,he]
  have h₃ : r*t ∈ R.residue t D := by
    have h' := (R.par D).mul_mem (mem_residue.mp hp)
      ((R.par D).inv_mem (mem_residue.mp hm))
    rw [← h₂,mul_inv_rev,inv_inv,← mul_assoc, mul_assoc t⁻¹,
      mul_inv_cancel_right] at h'
    exact mem_residue.mpr (by rw [← mul_assoc];exact h')
  obtain ⟨c,hc⟩ := ht d h₁ h₃
  have h₄ : f.run q (a * i c) = r*f.run q a := by rw [← hc,f.mul,h₁,mul_one]
  refine ⟨_,⟨c,rfl⟩,?_⟩
  dsimp only
  rw [h₄,← h₂,gap_left]
  exact hj z

end Parafree.Special.Graph.Travel

end

/-!
## A finite-state criterion for virtual specialness
-/

noncomputable section

namespace Parafree.Special.Graph.Travel

open scoped Classical

universe u v w

variable {S : Type u} {R : Graph S} {G : Type v} [Group G] {Q : Type w} [Group Q]
variable (f : R.Travel G Q) {x y : R.Cox} {D : Set S} {g h : G} {q : Q}


theorem kernel_cover [Finite Q] (q : Q) :
    ∃ n, ∀ a ∈ Set.range (f.run q), R.Near ((f.kernel q).range : Set R.Cox) n a := by
  choose t ht using (show ∀ z : f.state.range, ∃ a, f.state a = z.val from fun z => z.property)
  obtain ⟨n,hn⟩ := uniform (fun z => R.gap (f.run q (t z)) 1)
  refine ⟨n,?_⟩
  rintro _ ⟨g,rfl⟩
  let z : f.state.range := ⟨f.state g,g,rfl⟩
  let u := t z
  have he : f.state u = f.state g := ht z
  have hi : g*u⁻¹ ∈ f.state.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  refine ⟨f.run q (g*u⁻¹),⟨⟨_,hi⟩,rfl⟩,?_⟩
  have hh := (gap_left (f.run q (g*u⁻¹)) (f.run q u) 1).le.trans (hn z)
  rw [mul_one] at hh
  have h : f.run q (g*u⁻¹) * f.run q u = f.run q g := by
    rw [f.diff u he.symm,inv_mul_cancel_right]
  rwa [h] at hh

theorem kernel_qc [Finite S] [Finite Q] {n j : ℕ} (h : R.Atlas (f.run q) n j) :
    ∃ m, R.QC ((f.kernel q).range : Set R.Cox) m := by
  obtain ⟨l,hl⟩ := f.kernel_cover q
  exact ⟨0+0+routeBound S n j+l,h.qc.transfer hl
    fun _ ⟨g,e⟩ => Near.self (show _ ∈ Set.range (f.run q) from ⟨g.val,e⟩)⟩

theorem special {H : Type u} [Group H] [Finite Q] [Finite S]
    (F : R.Travel H Q) {n j : ℕ} (h : R.Atlas (F.run q) n j) :
    VirtuallyCompactSpecial H := by
  let _ : F.state.ker.FiniteIndex := inferInstance
  obtain ⟨_,hh⟩ := F.kernel_qc h
  exact (virtually_special (F.kernel q) (F.kernel_inj h.inj) hh).of_finiteIndex

end Parafree.Special.Graph.Travel

end
