module

public import Parafree.LocalHyperbolic
import Lean.Elab.Tactic.Omega

/-!
# The extension property of a relative free basis
-/

@[expose] public section

namespace Parafree.Coherence

universe u v w

variable {G : Type u} [Group G]

variable {D : Type v} [Group D] {U V W : Subgroup G} {x y : G} {S A : Set G}

/-- Only values on U are relevant. Keeping an ambient function avoids
reindexing each time the subgroup is enlarged. -/
def Law (U : Subgroup G) (f : G → D) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, f (x*y) = f x * f y

namespace Law

variable {f : G → D}

theorem one (h : Law U f) : f 1 = 1 := by
  have he := h _ U.one_mem _ U.one_mem
  rw [one_mul] at he
  exact (mul_left_cancel ((mul_one _).trans he)).symm

theorem inv (h : Law U f) (hx : x ∈ U) : f x⁻¹ = (f x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← h _ (U.inv_mem hx) _ hx,inv_mul_cancel,h.one]

theorem restrict (h : Law V f) (hle : U ≤ V) : Law U f :=
  fun _ hx _ hy => h _ (hle hx) _ (hle hy)

def hom (h : Law U f) : U →* D where
  toFun x := f x.val
  map_one' := h.one
  map_mul' x y := h _ x.property _ y.property

theorem extend (a : U →* D) :
    ∃ f : G → D, Law U f ∧ ∀ x : U, f x.val = a x := by
  classical
  let f (x : G) := if h : x ∈ U then a ⟨x,h⟩ else 1
  refine ⟨f,?_,fun x => dif_pos x.property⟩
  intro x hx y hy
  rw [show f (x*y) = a ⟨x*y,U.mul_mem hx hy⟩ from dif_pos (U.mul_mem hx hy)]
  unfold f
  rw [dif_pos hx,dif_pos hy]
  exact map_mul a ⟨x,hx⟩ ⟨y,hy⟩

end Law

/-- S generates V relative to U. -/
structure Generates (U V : Subgroup G) (S : Set G) : Prop where
  le : U ≤ V
  mem : S ⊆ V
  least : ∀ {W : Subgroup G}, U ≤ W → S ⊆ W → V ≤ W

theorem Generates.closure (h : Generates U V S) :
    Subgroup.closure ((U : Set G) ∪ S) = V :=
  le_antisymm ((Subgroup.closure_le _).mpr (Set.union_subset h.le h.mem))
    (h.least (fun _ hx => Subgroup.subset_closure (Or.inl hx))
      (fun _ hx => Subgroup.subset_closure (Or.inr hx)))

theorem Generates.eq_law (h : Generates U V S) {f k : G → D}
    (hf : Law V f) (hk : Law V k)
    (hu : ∀ x ∈ U, f x = k x) (hs : ∀ x ∈ S, f x = k x) : ∀ x ∈ V, f x = k x := by
  let W : Subgroup G :=
    { carrier := {x | x ∈ V ∧ f x = k x}
      one_mem' := ⟨V.one_mem,hf.one.trans hk.one.symm⟩
      mul_mem' := fun hx hy => ⟨V.mul_mem hx.1 hy.1,by
        rw [hf _ hx.1 _ hy.1,hk _ hx.1 _ hy.1,hx.2,hy.2]⟩
      inv_mem' := fun hx => ⟨V.inv_mem hx.1,by rw [hf.inv hx.1,hk.inv hx.1,hx.2]⟩ }
  have he : V ≤ W := h.least (fun _ hx => ⟨h.le hx,hu _ hx⟩)
    (fun _ hx => ⟨h.mem hx,hs _ hx⟩)
  exact fun _ hx => (he hx).2

def Extends (U V : Subgroup G) (S : Set G) : Prop :=
  ∀ (D : Type u) [Group D] (f z : G → D), Law U f →
    ∃ k : G → D, Law V k ∧ (∀ t ∈ U, k t = f t) ∧ ∀ t ∈ S, k t = z t

def RelativeMin (U V : Subgroup G) (n : ℕ) : Prop :=
  ∀ Y : Finset G, Generates U V Y → n ≤ Y.card

theorem minimal_excludes {Y : Finset G} (h : RelativeMin U V Y.card)
    (hg : Generates U V Y) (hx : x ∈ Y) : x ∉ U := by
  classical
  intro hu
  have he : Generates U V (Y.erase x) := by
    refine ⟨hg.le,fun _ hy => hg.mem (Finset.mem_of_mem_erase hy),?_⟩
    intro W hW hw
    apply hg.least hW
    intro y hy
    by_cases he : y = x
    · exact he.symm ▸ hW hu
    exact hw (Finset.mem_erase.mpr ⟨he,hy⟩)
  exact (Nat.not_le_of_lt (Finset.card_erase_lt_of_mem hx)) (h _ he)

end Parafree.Coherence
