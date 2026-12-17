module

public import Parafree.PowerGeneration
import Lean.Elab.Tactic.Omega

/-!
# A separated HNN presentation of a finite-index subgroup
-/

@[expose] public section

namespace Parafree.Coherence

universe u

variable {G B : Type u} [Group G] [Group B]

/-- The basis complement of A in B is specified by its universal property. -/
structure Complement (A : Subgroup B) where
  S : Set B
  finite : S.Finite
  generate : ∀ J : Subgroup B, A ≤ J → S ⊆ J → J = ⊤
  extend : ∀ (D : Type u) [Group D] (f : A →* D) (z : S → D),
    ∃ k : B →* D, (∀ a : A, k a.val = f a) ∧ (∀ b : S, k b.val = z b)

structure SplitHNN (G : Type u) [Group G] where
  B : Type u
  [group : Group B]
  [free : IsFreeGroup B]
  [fg : Group.FG B]
  A : Subgroup B
  fgA : A.FG
  comp : Complement A
  β : A →* B
  mono : Function.Injective β
  separated : ∀ b : B, ∀ x : A, b * β x * b⁻¹ ∈ A → x = 1
  i : B →* G
  inj : Function.Injective i
  t : G
  rel : ∀ x : A, t * i x.val * t⁻¹ = i (β x)
  gen : ∀ J : Subgroup G, t ∈ J → (∀ b, i b ∈ J) → J = ⊤
  univ : ∀ (X : Type u) [Group X] (f : B →* X) (a : X),
    (∀ x : A, f (β x) = a * f x.val * a⁻¹) →
    ∃ k : G →* X, k t = a ∧ ∀ b, k (i b) = f b

attribute [instance] SplitHNN.group SplitHNN.free SplitHNN.fg

def HasSplitCover (G : Type u) [Group G] : Prop :=
  ∃ J : Subgroup G, J.FiniteIndex ∧ Nonempty (SplitHNN J)

theorem complement_of_relative {U V : Subgroup G} {S : Set G} (h : Generates U V S)
    (hs : S.Finite) (he : Extends U V S) :
    Nonempty (Complement (U.subgroupOf V)) := by
  classical
  let T := V.subtype ⁻¹' S
  have hf : T.Finite := hs.preimage (Set.injOn_of_injective V.subtype_injective)
  refine ⟨T,hf,?_,?_⟩
  · intro J hu hS
    have hl : V ≤ J.map V.subtype := by
      apply h.least
      · intro x hx
        exact Subgroup.mem_map.mpr ⟨⟨x,h.le hx⟩,hu hx,rfl⟩
      intro x hx
      exact Subgroup.mem_map.mpr ⟨⟨x,h.mem hx⟩,hS hx,rfl⟩
    apply top_unique
    intro x _
    obtain ⟨y,hy,hxy⟩ := Subgroup.mem_map.mp (hl x.property)
    exact (V.subtype_injective hxy) ▸ hy
  intro D _ f z
  let e := Subgroup.subgroupOfEquivOfLe h.le
  obtain ⟨F,hF,hF'⟩ := Law.extend (f.comp e.symm.toMonoidHom)
  let Z (x : G) := if h₁ : x ∈ S then z ⟨⟨x,h.mem h₁⟩,h₁⟩ else 1
  obtain ⟨k,hk,h₁,h₂⟩ := he D F Z hF
  refine ⟨hk.hom,?_,?_⟩
  · intro a
    change k a.val.val = f a
    refine (h₁ a.val.val a.property).trans ((hF' (e a)).trans ?_)
    exact congrArg f (e.symm_apply_apply a)
  intro x
  change k x.val.val = z x
  exact (h₂ x.val.val x.property).trans (dif_pos x.property)

end Parafree.Coherence
