module

public import Parafree.CosetCocycle
import Lean.Elab.Tactic.Omega

/-!
# A cocycle supported on one orbit of cosets
-/

@[expose] public section

namespace Parafree.Coherence.Factor

universe u v w

variable {G : Type u} [Group G]

open Dehn.Extension

variable {U V J : Subgroup G} {D : Type u} [Group D] {S : Set G}
    {x y g : G} {q : G ⧸ J}

open scoped Classical

def Mark (U : Subgroup G) (q : G ⧸ J) : Prop :=
  ∃ x ∈ U, (QuotientGroup.mk x : G ⧸ J) = q

theorem marked (U J : Subgroup G) : Mark (J := J) U (start J) := ⟨1,U.one_mem,rfl⟩

theorem mark_iff (hx : x ∈ U) : Mark (J := J) U (x⁻¹ • q) ↔ Mark (J := J) U q := by
  constructor
  · rintro ⟨y,hy,he⟩
    refine ⟨x*y,U.mul_mem hx hy,?_⟩
    change x • (QuotientGroup.mk y : G ⧸ J) = q
    rw [he,smul_inv_smul]
  rintro ⟨y,hy,he⟩
  refine ⟨x⁻¹*y,U.mul_mem (U.inv_mem hx) hy,?_⟩
  change x⁻¹ • (QuotientGroup.mk y : G ⧸ J) = _
  rw [he]

theorem mark_reps (U J : Subgroup G) :
    ∃ r : G ⧸ J → G, r (start J) = 1 ∧ ∀ q, Mark (J := J) U q →
      r q ∈ U ∧ (QuotientGroup.mk (r q) : G ⧸ J) = q := by
  have hex (q : G ⧸ J) : ∃ g : G, (q = start J → g = 1) ∧ (Mark (J := J) U q →
      g ∈ U ∧ (QuotientGroup.mk g : G ⧸ J) = q) := by
    by_cases h : q = start J
    · subst q;exact ⟨1,fun _ => rfl,fun _ => ⟨U.one_mem,rfl⟩⟩
    by_cases hm : Mark (J := J) U q
    · obtain ⟨x,hx,he⟩ := hm
      exact ⟨x,fun h' => (h h').elim,fun _ => ⟨hx,he⟩⟩
    exact ⟨1,fun _ => rfl,fun h' => (hm h').elim⟩
  choose r h₁ h₂ using hex
  exact ⟨r,h₁ _ rfl,h₂⟩

theorem marked_cocycle {f : G → D} (h : Law (U ⊓ J) f) :
    ∃ c : G → G ⧸ J → D, Cocy (J := J) U c ∧
      (∀ x ∈ U ⊓ J, c x (start J) = f x) ∧
      ∀ x q, ¬Mark (J := J) U q → c x q = 1 := by
  obtain ⟨r,hr,hr'⟩ := mark_reps U J
  let leg (x : G) (q : G ⧸ J) := (r q)⁻¹ * (x * r (x⁻¹ • q))
  let c (x : G) (q : G ⧸ J) := if Mark (J := J) U q then f (leg x q) else 1
  have hm {x : G} (hx : x ∈ U) {q : G ⧸ J} (hq : Mark (J := J) U q) :
      leg x q ∈ U ⊓ J := by
    obtain ⟨h₁,h₂⟩ := hr' _ hq
    obtain ⟨h₃,h₄⟩ := hr' _ ((mark_iff hx).mpr hq)
    refine ⟨U.mul_mem (U.inv_mem h₁) (U.mul_mem hx h₃),QuotientGroup.eq.mp ?_⟩
    change (QuotientGroup.mk (r q) : G ⧸ J) = x • (QuotientGroup.mk (r (x⁻¹ • q)) : G ⧸ J)
    rw [h₂,h₄,smul_inv_smul]
  refine ⟨c,?_,?_,fun _ _ hn => if_neg hn⟩
  · intro x hx y hy q
    unfold c
    by_cases hq : Mark (J := J) U q
    · have hq' := (mark_iff hx).mpr hq
      rw [if_pos hq,if_pos hq,if_pos hq',← h _ (hm hx hq) _ (hm hy hq')]
      simp only [leg,mul_inv_rev,mul_smul,mul_assoc,mul_inv_cancel_left]
    rw [if_neg hq,if_neg hq,if_neg (mt (mark_iff hx).mp hq),one_mul]
  intro x hx
  unfold c leg
  rw [if_pos (marked U J),show x⁻¹ • start J = start J from
    Fractions.start_fixed J ⟨_,J.inv_mem hx.2⟩,hr,inv_one,mul_one,one_mul]

end Parafree.Coherence.Factor
