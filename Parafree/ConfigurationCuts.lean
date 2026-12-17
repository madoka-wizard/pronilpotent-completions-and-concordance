module

public import Parafree.Configurations
public import Parafree.Walls
import Lean.Elab.Tactic.Omega

/-!
# Relative cuts defined by finitely many coordinates
-/

@[expose] public section

namespace Parafree.Almost.World

universe u v w z

variable {G : Type u} [Group G] {V : Type v} [MulAction G V]
  {I : Type w} [MulAction G I] {Z : Type z}

variable (W : World G V I Z) {H L : Subgroup G} {x y : V} {i : I}

variable {K : Type u} [Group K] (q : K →* G) {A B : Set K}


open Cuts

/-- Finite coordinate tests, evaluated on the orbit of the base point. -/
def Local (A : Set K) : Prop :=
  ∃ S : Set I, S.Finite ∧ ∀ x y : K,
    (∀ i ∈ S, W.atCoord (q x • W.base) i = W.atCoord (q y • W.base) i) →
    (x ∈ A ↔ y ∈ A)

def Relative (H : Subgroup G) (A : Set K) : Prop :=
  ∀ x y : K, (q x)⁻¹ * q y ∈ H → (x ∈ A ↔ y ∈ A)

def tests (H : Subgroup G) : Set (Set K) :=
  {A | W.Local q A ∧ Relative q H A ∧ A.Infinite ∧ Aᶜ.Infinite}

theorem Local.compl (h : W.Local q A) : W.Local q Aᶜ := by
  obtain ⟨S,hs,h⟩ := h
  exact ⟨S,hs,fun x y he => not_congr (h x y he)⟩

theorem Local.inter (h : W.Local q A) (h' : W.Local q B) : W.Local q (A ∩ B) := by
  obtain ⟨S,hs,h⟩ := h
  obtain ⟨T,ht,k⟩ := h'
  exact ⟨S ∪ T,hs.union ht,fun x y he => and_congr
    (h x y fun i hi => he i (Or.inl hi)) (k x y fun i hi => he i (Or.inr hi))⟩

theorem Local.almost (hq : Function.Injective q) (h : W.Local q A) : Almost A := by
  obtain ⟨S,hs,h⟩ := h
  intro s
  apply ((W.finite_hits W.base (q s • W.base) hs).preimage hq.injOn).subset
  intro x hx
  by_contra hn
  apply hx
  refine h x (x*s) (fun i hi => ?_)
  rw [map_mul,mul_smul]
  exact Classical.byContradiction fun he => hn ⟨i,hi,he⟩

theorem Local.wall (h : W.Local q A) (g : K) : W.Local q (Cuts.wall A g) := by
  obtain ⟨S,hs,h⟩ := h
  refine ⟨_,hs.image (fun i => q g • i), fun x y he => h (g⁻¹*x) (g⁻¹*y) ?_⟩
  intro i hi
  apply (W.move (q g) _ _ _).mp
  simp only [map_mul,map_inv,mul_smul,smul_inv_smul]
  exact he _ ⟨i,hi,rfl⟩

theorem Relative.compl (h : Relative q H A) : Relative q H Aᶜ :=
  fun x y he => not_congr (h x y he)

theorem Relative.inter (h : Relative q H A) (h' : Relative q H B) : Relative q H (A ∩ B) :=
  fun x y he => and_congr (h x y he) (h' x y he)

theorem Relative.wall (h : Relative q H A) (g : K) : Relative q H (Cuts.wall A g) := by
  intro x y he
  exact h (g⁻¹*x) (g⁻¹*y) (by simpa [mul_assoc] using he)

theorem tests_admissible (hq : Function.Injective q) (H : Subgroup G) :
    Admissible (W.tests q H) where
  almost _ h := Local.almost W q hq h.1
  large _ h := h.2.2.1
  compl _ h := ⟨Local.compl W q h.1,Relative.compl q h.2.1,h.2.2.2,by simpa using h.2.2.1⟩
  inter _ h _ h' ha hb :=
    ⟨Local.inter W q h.1 h'.1,Relative.inter q h.2.1 h'.2.1,ha,
     hb.mono (by intro x hx h1; exact hx.1 h1.1)⟩

theorem tests_wall (H : Subgroup G) (A : Set K) (h : A ∈ W.tests q H) (g : K) :
    wall A g ∈ W.tests q H := by
  have lg (P : Set K) (hp : P.Infinite) : (wall P g).Infinite := by
    intro he
    apply hp
    apply (he.image (fun t => g⁻¹*t)).subset
    exact fun x hx => ⟨g*x,(mem_wall.mpr (by simpa using hx)),inv_mul_cancel_left _ _⟩
  exact ⟨Local.wall W q h.1 g,Relative.wall q h.2.1 g,lg _ h.2.2.1,lg _ h.2.2.2⟩

theorem nested_test [Group.FG K] (hq : Function.Injective q) (h : (W.tests q H).Nonempty) :
    ∃ A ∈ W.tests q H, WallSystem A :=
  exists_walls h (W.tests_admissible q hq H) (W.tests_wall q H)

end Parafree.Almost.World
