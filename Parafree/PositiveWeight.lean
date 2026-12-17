module

public import Parafree.IntegerWeight
import Lean.Elab.Tactic.Omega

/-!
# Preservation of finitely many strict lexicographic inequalities
-/

@[expose] public section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}

variable {m : ℕ} {a b g t : G} {s : Bool}

namespace Weight

variable (W : Weight T m)

theorem first_place (h : T.Up false m g) :
    ∃ i k : ℕ, i < m ∧ g ∈ T.N i ∧ (∀ j < k, T.deg i g j = 0) ∧ 0 < T.deg i g k := by
  obtain ⟨i,hi,hg,he⟩ := h
  change ∃ k, (∀ j < k, (0 : ℤ) = T.deg i g j) ∧ 0 < T.deg i g k at he
  obtain ⟨k,hk,hk'⟩ := he
  exact ⟨i,k,hi,hg,fun j hj => (hk j hj).symm,hk'⟩

theorem pivot (S : Finset G) (hne : S.Nonempty) (h : ∀ a ∈ S, T.Up false m a) :
    ∃ V : Weight T m, (∀ a ∈ S, 0 ≤ V.val a) ∧ ∃ a ∈ S, 0 < V.val a := by
  classical
  choose i k hi hn hk hp using fun t : S => first_place (h _ t.property)
  obtain ⟨g,hg⟩ := hne
  obtain ⟨a,_,ha⟩ := Finset.univ.exists_min_image i
    ⟨⟨g,hg⟩,Finset.mem_univ _⟩
  let U := Finset.univ.filter (fun t => i t = i a)
  obtain ⟨b,hb,hb'⟩ := U.exists_min_image k
    ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  have he := (Finset.mem_filter.mp hb).2
  refine ⟨coordinate T (hi b) (k b),?_,b.val,b.property,hp b⟩
  intro t ht
  let c : S := ⟨t,ht⟩
  change 0 ≤ T.deg (i b) c.val (k b)
  have he' : i b ≤ i c := he.trans_le (ha c (Finset.mem_univ _))
  rcases he'.eq_or_lt with he'|hlt
  · have hl := hb' c (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he'.symm.trans he⟩)
    rw [he']
    rcases hl.eq_or_lt with hu|hu
    · rw [hu];exact (hp c).le
    rw [hk c _ hu]
  have hm := T.antitone hlt (hn c)
  rw [(T.ker _ _ (T.le _ (T.antitone hlt.le (hn c)))).mpr hm]
  exact le_rfl

theorem preserve (T : Tower G) (m : ℕ) (S : Finset G) (h : ∀ a ∈ S, T.Up false m a) :
    ∃ W : Weight T m, ∀ a ∈ S, 0 < W.val a := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · obtain ⟨V,hV,a,ha,hpos⟩ := pivot S hn h
      let S' := S.filter fun g => V.val g = 0
      have hlt : S' ⊂ S :=
        ⟨Finset.filter_subset _ _,fun hu => hpos.ne' (Finset.mem_filter.mp (hu ha)).2⟩
      obtain ⟨W,hW⟩ := ih S' hlt (fun t ht => h _ (hlt.1 ht))
      obtain ⟨c,hc⟩ := (S.image fun t => -W.val t).exists_le
      let d := max c 0 + 1
      refine ⟨W.combine V d,fun t ht => ?_⟩
      change 0 < W.val t + d * V.val t
      rcases (hV t ht).eq_or_lt with he|hu
      · rw [← he,mul_zero,add_zero]
        exact hW _ (Finset.mem_filter.mpr ⟨ht,he.symm⟩)
      have hd : 0 ≤ d := by unfold d;omega
      have hz := hc _ (Finset.mem_image.mpr ⟨t,ht,rfl⟩)
      have hgt : -W.val t < d := by unfold d;omega
      have hmul := mul_le_mul_of_nonneg_left (show 1 ≤ V.val t by omega) hd
      rw [mul_one] at hmul
      omega
    exact ⟨nil T m,fun t ht => False.elim (hn ⟨t,ht⟩)⟩

end Weight

end Parafree.Fractions
