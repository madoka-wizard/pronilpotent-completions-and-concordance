module

public import Parafree.SeparateTerms
public import Parafree.IntegralDepth
import Lean.Elab.Tactic.Omega

/-!
# Inversion at a depth separating a finite support
-/

@[expose] public section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}

namespace System

variable (P : System T M) {i j m : ℕ} {x y : M.D}

theorem inv_terms (i n : ℕ) {S : Set G} (hS : S ⊆ T.N i)
    (hs : Apart (T.N (i+n)) S) (hx : Terms M.act S x) :
    x⁻¹ ∈ P.ring i n := by
  induction n generalizing i S x with
  | zero =>
    by_cases hn : x = 0
    · rw [hn,inv_zero];exact zero_mem _
    obtain ⟨g,hg⟩ := hx.nonempty hn
    obtain ⟨a,rfl⟩ := hx.one_term (g := g)
      (fun t ht => hs t ht g hg ((T.N i).mul_mem (hS ht) ((T.N i).inv_mem (hS hg))))
    rw [ring,bundle]
    exact M.inv_monomial P.prime _ a (hS hg)
  | succ n ih =>
    by_cases hn : x = 0
    · rw [hn,inv_zero];exact zero_mem _
    have ht := P.mem_next.mp (P.ring_terms (n+1) hx hS)
    refine P.mem_next.mpr ⟨inv_mem ht.1,fun s g => ?_⟩
    rw [map_inv₀]
    have hm := conj_mem g ht.1
    have hu : conj M.act g x ≠ 0 := (map_ne_zero_iff _ (conj M.act g).injective).mpr hn
    obtain ⟨t,h₁,h₂,_⟩ := (P.axis i s).lead hm hu
    apply Axis.fits_inv hm hu (ht.2 s g) h₁ h₂
    have hsub : ((fun z => z*t⁻¹) '' ((fun z => g*z*g⁻¹) '' S)) ⊆ T.N i := by
      rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
      exact (T.N i).mul_mem ((T.core_normal _).conj_mem _ (hS ha) _) ((T.N i).inv_mem h₁)
    have hc := Terms.take (P.axis i s) ((hx.conjugate g).right t⁻¹) hsub
    rw [show i+n.succ = i+1+n by omega] at hs
    exact ih (i+1) Set.inter_subset_right
      (((hs.conjugate g).right t⁻¹).subset Set.inter_subset_left) hc

theorem separate (T : Tower G) (i : ℕ) {S : Set G} (hS : S.Finite) :
    ∃ n, Apart (T.N (i+n)) S := by
  let _ := hS.fintype
  have hex (a : S × S) : ∃ j, a.1.val*a.2.val⁻¹ ∈ T.N j → a.1.val = a.2.val := by
    by_cases he : a.1.val = a.2.val
    · exact ⟨0,fun _ => he⟩
    obtain ⟨n,hn⟩ := T.sep _ (mt mul_inv_eq_one.mp he)
    exact ⟨n,fun h => False.elim (hn h)⟩
  choose j hj using hex
  obtain ⟨n,hn⟩ := (Set.finite_range j).bddAbove
  refine ⟨n,fun a ha b hb he => ?_⟩
  let t : S × S := (⟨a,ha⟩,⟨b,hb⟩)
  exact hj t (T.antitone ((hn (Set.mem_range_self t)).trans (Nat.le_add_left _ _)) he)

theorem inv_base (hx : x ∈ P.ring i 0) : ∃ n, x⁻¹ ∈ P.ring i n := by
  obtain ⟨S,hS,hsub,hx'⟩ := (P.mem_base.mp hx).finite
  obtain ⟨n,hn⟩ := separate T i hS
  exact ⟨n,P.inv_terms i n hsub hn hx'⟩

end System

end Parafree.Fractions
