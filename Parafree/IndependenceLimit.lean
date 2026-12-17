module

public import Parafree.DivisionLimit
public import Parafree.CosetSlices
public import Mathlib.Algebra.Group.Subgroup.Ker
import Lean.Elab.Tactic.Omega

/-!
# Independence of cosets under passage to ultraproducts
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G] {D : Type v} [DivisionRing D]
  {σ : G →* D} {H : Subgroup G} {x y : D}


open Filter

variable {Q : Type w} [Group Q]

theorem Independent.pullback {τ : Q →* D} (f : G →* Q) (h : f.ker ≤ H)
    (hi : Independent τ (H.map f)) : Independent (τ.comp f) H := by
  have hc : hull (τ.comp f) H ≤ hull τ (H.map f) :=
    Subfield.closure_mono (by
      rintro _ ⟨g,hg,rfl⟩
      exact ⟨f g,Subgroup.mem_map.mpr ⟨_,hg,rfl⟩,rfl⟩)
  intro x hx ho
  apply hi x (hc hx)
  clear hx
  induction ho with
  | zero => exact .zero
  | @term x g h₁ hg =>
    refine Exterior.term (σ := τ) (g := f g) (hc h₁) ?_
    intro he
    obtain ⟨k,hk,hk'⟩ := Subgroup.mem_map.mp he
    have hu : k⁻¹*g ∈ H := h (MonoidHom.mem_ker.mpr
      (by rw [map_mul,map_inv,hk',inv_mul_cancel]))
    exact hg (by simpa using H.mul_mem hk hu)
  | add _ _ h₁ h₂ => exact .add h₁ h₂

namespace Limit

variable {R : ℕ → Type v} [∀ i, DivisionRing (R i)] (L : Limit R)
  (τ : ∀ i, G →* R i) {a : L.D}

noncomputable def act : G →* L.D where
  toFun g := L.out fun i => τ i g
  map_one' := by simp only [map_one];exact L.out.map_one
  map_mul' x y := by
    rw [← map_mul]
    exact congrArg L.out (funext fun i => map_mul (τ i) x y)

theorem lift_hull (h : a ∈ hull (L.act τ) H) :
    ∃ x : ∀ i, R i, L.out x = a ∧ ∀ᶠ i in along, x i ∈ hull (τ i) H := by
  unfold hull at h
  induction h using Subfield.closure_induction with
  | mem x hx =>
    obtain ⟨g,hg,rfl⟩ := hx
    exact ⟨fun i => τ i g,rfl,Eventually.of_forall (fun _ => in_hull hg)⟩
  | one => exact ⟨1,map_one _,Eventually.of_forall fun _ => one_mem _⟩
  | add _ _ _ _ ih ih' =>
    obtain ⟨x,rfl,hx⟩ := ih
    obtain ⟨y,rfl,hy⟩ := ih'
    exact ⟨x+y,map_add _ _ _,(hx.and hy).mono fun _ he => add_mem he.1 he.2⟩
  | neg _ _ ih =>
    obtain ⟨x,rfl,hx⟩ := ih
    exact ⟨-x,map_neg _ _,hx.mono fun _ he => neg_mem he⟩
  | inv _ _ ih =>
    obtain ⟨x,rfl,hx⟩ := ih
    exact ⟨_,L.inv x,hx.mono fun _ he => inv_mem he⟩
  | mul _ _ _ _ ih ih' =>
    obtain ⟨x,rfl,hx⟩ := ih
    obtain ⟨y,rfl,hy⟩ := ih'
    exact ⟨x*y,map_mul _ _ _,(hx.and hy).mono fun _ he => mul_mem he.1 he.2⟩

theorem lift_outside (h : Outside (L.act τ) H a) :
    ∃ x : ∀ i, R i, L.out x = a ∧ ∀ᶠ i in along, Outside (τ i) H (x i) := by
  induction h with
  | zero => exact ⟨0,map_zero _,Eventually.of_forall fun _ => .zero⟩
  | @term a g ha hg =>
    obtain ⟨x,rfl,hx⟩ := L.lift_hull τ (H := H) ha
    exact ⟨x*(fun i => τ i g),map_mul _ _ _,hx.mono fun _ he => .term he hg⟩
  | add _ _ ih ih' =>
    obtain ⟨x,rfl,hx⟩ := ih
    obtain ⟨y,rfl,hy⟩ := ih'
    exact ⟨x+y,map_add _ _ _,(hx.and hy).mono fun _ he => .add he.1 he.2⟩

theorem independent (hi : ∀ᶠ i in along, Independent (τ i) H) :
    Independent (L.act τ) H := by
  intro a ha ho
  obtain ⟨x,rfl,hx⟩ := L.lift_hull τ ha
  obtain ⟨y,he,hy⟩ := L.lift_outside τ ho
  apply (L.eq_zero _).mpr
  filter_upwards [hi,hx,hy,(L.eq _ _).mp he] with i h h₁ h₂ h₃
  exact h _ h₁ (h₃ ▸ h₂)

end Limit

end Parafree.Fractions
