module

public import Parafree.ProTests
import Lean.Elab.Tactic.Omega

/-!
# Factorization through finite images and open normal quotients
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w z

variable {α G J : Type u} [Group G] [Group J] {B : Type v} [Group B]
  {D : Type w} [Group D] {p : ℕ}

theorem eq_on_fibers {a : G →* B} {b : G →* D} (h : a.ker ≤ b.ker)
    {x y : G} (he : a x = a y) : b x = b y := by
  rw [← mul_inv_eq_one,← map_inv,← map_mul]
  exact MonoidHom.mem_ker.mp (h (MonoidHom.mem_ker.mpr
    (by rw [map_mul,map_inv,he,mul_inv_cancel])))

theorem through (a : G →* B) (b : G →* D) (t : J →* B)
    (h : a.ker ≤ b.ker) (ht : ∀ x, ∃ g, a g = t x) :
    ∃ k : J →* D, t.ker ≤ k.ker ∧ ∀ x g, a g = t x → k x = b g := by
  choose i hi using ht
  let k : J →* D :=
    { toFun := fun x => b (i x)
      map_one' := (eq_on_fibers h (show a (i 1) = a 1 by rw [hi,map_one,map_one])).trans (map_one b)
      map_mul' := fun x y => (eq_on_fibers h (show a (i (x*y)) = a (i x * i y) by
        rw [hi,map_mul,map_mul,hi,hi])).trans (map_mul b _ _) }
  refine ⟨k,fun x hx => ?_,fun x g hg => eq_on_fibers h ((hi x).trans hg.symm)⟩
  exact h ((hi x).trans (MonoidHom.mem_ker.mp hx))

variable {H : Subgroup G} {e : G →* P α}

theorem OpenAt.quotient [H.Normal] (h : OpenAt p e H) :
    IsPGroup p (G ⧸ H) := by
  obtain ⟨R,hr,hf,hp,q,hq,hu⟩ := h
  let a := q.comp e
  have hk : a.ker ≤ (QuotientGroup.mk' H).ker := by
    rw [QuotientGroup.ker_mk'];exact hu
  obtain ⟨k,_,he⟩ := through a (QuotientGroup.mk' H) a.range.subtype hk
    (fun x => x.property)
  refine (hp.to_subgroup a.range).of_surjective k (fun y => ?_)
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective H y
  exact ⟨a.rangeRestrict x,he _ _ rfl⟩

theorem OpenAt.pindex [H.Normal] (hp : p.Prime) (h : OpenAt p e H) :
    ∃ b : ℕ, H.index = p ^ b := by
  let _ := h.finiteIndex
  let _ : Fact p.Prime := ⟨hp⟩
  rw [H.index_eq_card]
  exact h.quotient.exists_card_eq

theorem OpenAt.conjugate (h : OpenAt p e H) (t : G) :
    OpenAt p e (H.comap (MulAut.conj t).toMonoidHom) := by
  obtain ⟨R,hr,hf,hp,q,hq,hu⟩ := h
  exact ⟨R,hr,hf,hp,q,hq,fun x hx => hu ((q.comp e).normal_ker.conj_mem x hx t)⟩

theorem OpenAt.normal_refine (h : OpenAt p e H) :
    ∃ U : Subgroup G, OpenAt p e U ∧ U.Normal ∧ U ≤ H := by
  obtain ⟨R,hr,hf,hp,q,hq,hu⟩ := h
  exact ⟨_,small_test hp hq e,inferInstance,hu⟩

theorem free_lift [IsFreeGroup G] (π : D →* B) (hs : Function.Surjective π) (f : G →* B) :
    ∃ t : G →* D, π.comp t = f := by
  let b := IsFreeGroup.basis G
  choose u hu using fun i => hs (f (b i))
  refine ⟨b.lift u,b.ext_hom _ _ (fun i => ?_)⟩
  simpa using hu i

end Parafree.Pro
