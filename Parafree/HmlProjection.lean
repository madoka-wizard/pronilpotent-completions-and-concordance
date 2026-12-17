module

public import Parafree.HmlCentralPiece
import Lean.Elab.Tactic.Omega

/-!
# One coordinate retraction is injective on the whole finitely generated subgroup
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro.Homology.Retraction

universe u

variable {α G : Type u} [Group G] {p : ℕ} [Fact p.Prime] {e : G →* P α}
    {S : Finset α}

abbrev toFactor (e : G →* P α) (S : Finset α) := (induced (cut S)).comp e

/-- Keeping the elementary abelian quotient keeps every finite p-test.
Use lifting in the smaller free factor and compare the two lifts. -/
theorem keep_all (ht : OpenAt p (toFactor e S) (testKernel e p p))
    {Q : Type u} [Group Q] [Finite Q] (hp : IsPGroup p Q)
    {f : G →* Q} (hf : Small p e f) : Small p (toFactor e S) f := by
  induction h : Nat.card Q using Nat.strong_induction_on generalizing Q with
  | h n ih =>
    rcases subsingleton_or_nontrivial Q with hs|hn
    · exact (open_top (toFactor e S) p).mono (fun x _ => Subsingleton.elim _ _)
    obtain ⟨Z,hc,hz⟩ := central_piece hp
    let _ := central_normal hc
    let q := QuotientGroup.mk' Z
    have hu := ih _ ((smaller hz).trans_eq h) (hp.to_quotient Z) (hf.comp q) rfl
    obtain ⟨g,hg,he⟩ := hu.lift (Fact.out : p.Prime) hp q (QuotientGroup.mk'_surjective _)
    have hd (x : G) : f x * (g x)⁻¹ ∈ Z := by
      have hx : q (g x) = q (f x) := DFunLike.congr_fun he x
      apply (QuotientGroup.eq_one_iff _).mp
      change q (f x * (g x)⁻¹) = 1
      rw [map_mul,map_inv,hx,mul_inv_cancel]
    obtain ⟨t,ht',heq⟩ := compare_char hc hz hd hf (pullback_open hg)
    exact (ht.inf hg.openAt).mono (fun x hx =>
      (heq x (mem_testKernel.mp hx.1 t ht')).trans (MonoidHom.mem_ker.mp hx.2))

theorem faithful (he : Function.Injective e)
    (ht : OpenAt p (toFactor e S) (testKernel e p p)) : Function.Injective (toFactor e S) := by
  have hk (x : G) (hx : toFactor e S x = 1) : x = 1 := by
    by_contra hn
    obtain ⟨R,hR,hfin,hp,f,hf,hnf⟩ := small_residual he (Fact.out : p.Prime) hn
    obtain ⟨D,hD,_,_,a,_,ha⟩ := keep_all ht hp hf
    exact hnf (ha (show a (toFactor e S x) = 1 by rw [hx,map_one]))
  intro x y heq
  exact mul_inv_eq_one.mp (hk _ (by rw [map_mul,map_inv,heq,mul_inv_cancel]))

/-- Page 3, arbitrary rank. No countability hypothesis on the alphabet. -/
theorem single_projection [Group.FG G] (he : Function.Injective e) :
    ∃ S : Finset α, Function.Injective (toFactor e S) := by
  obtain ⟨S,hS⟩ := keep_open (open_testKernel e 2 2)
  exact ⟨S,faithful he hS⟩

end Parafree.Pro.Homology.Retraction
