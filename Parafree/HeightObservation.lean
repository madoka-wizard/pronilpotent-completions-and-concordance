module

public import Parafree.HeightTest
import Lean.Elab.Tactic.Omega

/-!
# The characters of a finitely generated subgroup determine the height
-/

@[expose] public section

namespace Parafree.Height

universe u v

open Fractions

variable {G : Type u} [Group G] {Q : Type u} [Group Q] {p r : ℕ}
    {χ : G →* Multiplicative ℤ} {b t x y : G}
    {M : Type v} [Group M] {ι : M →* G}

def values (χ : G →* Multiplicative ℤ) (b : G) (ι : M →* G) :
    Set (Multiplicative ℤ) :=
  {z | ∃ g : G, χ g = z ∧ ∃ x : M, ι x = g * b * g⁻¹}

theorem equal_height (hp : p.Prime) (hl : Lifts G p)
    (h₁ : Distinguishes p b t) (h₂ : Distinguishes p t b)
    (hb : χ b = 1) (hi : ∀ i, χ (ι i) = 1)
    {i j : M} (hx : ι i = x*b*x⁻¹) (hy : ι j = y*b*y⁻¹)
    (h : ∀ f : M →* Cp p, f i = f j) : χ x = χ y := by
  apply projection hp
  intro Q _ _ hQ q hq
  have hb' : q b = 1 := hq (MonoidHom.mem_ker.mpr hb)
  have hi' (l : M) : q (ι l) = 1 := hq (MonoidHom.mem_ker.mpr (hi l))
  let a := regular Q p (q x) - regular Q p (q y)
  have he : a = 0 ∧ (0 : GroupRing Q p) = 0 := by
    apply no_pair_relation hp hQ hl h₁ h₂ q
    intro d hd
    rw [zero_mul,add_zero]
    unfold a
    rw [sub_mul,sub_eq_zero,← move_cross hd hb',← move_cross hd hb',← hx,← hy]
    apply MonoidAlgebra.ext
    apply Finsupp.ext
    intro z
    obtain ⟨f,hf⟩ := coordinate hi' hd z
    rw [← hf,← hf,h f]
  let _ : Fact p.Prime := ⟨hp⟩
  exact MonoidAlgebra.of_injective (sub_eq_zero.mp he.1)

theorem finite_open [Group.FG M] (hp : p.Prime) (hl : Lifts G p)
    (h₁ : Distinguishes p b t) (h₂ : Distinguishes p t b)
    (hb : χ b = 1) (hi : ∀ i, χ (ι i) = 1) : (values χ b ι).Finite := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have ht : Finite (M →* Cp p) := finite_hom_of_fg
  have hex (z : values χ b ι) : ∃ g : G, χ g = z.val ∧ ∃ x : M, ι x = g*b*g⁻¹ := z.property
  choose g hg i he using hex
  let code (z : values χ b ι) (f : M →* Cp p) := f (i z)
  have hinj : Function.Injective code := by
    intro z z' h
    apply Subtype.ext
    rw [← hg z,← hg z']
    exact equal_height hp hl h₁ h₂ hb hi (he z) (he z') (congrFun h)
  exact Set.finite_coe_iff.mp (Finite.of_injective code hinj)

end Parafree.Height
