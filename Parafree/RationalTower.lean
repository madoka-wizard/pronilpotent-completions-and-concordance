module

public import Parafree.Indicable
public import Parafree.Chain
import Lean.Elab.Tactic.Omega

/-!
# Virtual characters and the residual tower of abelian-by-finite quotients
-/

@[expose] public section

namespace Parafree.Fractions

universe u v w

variable {G : Type u} [Group G]


/-- `N (i+1)` is the kernel of the vector-valued character on `H i`.
The characters are extended as functions on the ambient group for ease of indexing. -/
structure Tower (G : Type u) [Group G] where
  H : ℕ → Subgroup G
  N : ℕ → Subgroup G
  open_normal : ∀ i, (H i).Normal
  core_normal : ∀ i, (N i).Normal
  index : ∀ i, (H i).FiniteIndex
  start : N 0 = ⊤
  desc : Antitone H
  antitone : Antitone N
  le : ∀ i, N i ≤ H i
  sep : ∀ x : G, x ≠ 1 → ∃ i, x ∉ N i
  deg : ℕ → G → ℕ → ℤ
  product : ∀ i, ∀ x ∈ H i, ∀ y ∈ H i, deg i (x*y) = deg i x + deg i y
  ker : ∀ i, ∀ x ∈ H i, deg i x = 0 ↔ x ∈ N (i+1)

attribute [instance] Tower.open_normal Tower.core_normal Tower.index

noncomputable def coreAt (G : Type u) [Group G] (p : ℕ) : ℕ → Subgroup G
  | 0 => ⊤
  | i+1 => (rationalKernel (pSeries G p i)).map (pSeries G p i).subtype

theorem mem_coreAt {p i : ℕ} {x : G} (hx : x ∈ pSeries G p i) :
    x ∈ coreAt G p (i+1) ↔ (⟨x,hx⟩ : pSeries G p i) ∈ rationalKernel (pSeries G p i) := by
  change x ∈ (rationalKernel (pSeries G p i)).map (pSeries G p i).subtype ↔ _
  rw [Subgroup.mem_map]
  exact ⟨fun ⟨⟨y,hy⟩,hm,e⟩ => by change y = x at e; subst x; exact hm,
    fun hm => ⟨_,hm,rfl⟩⟩

theorem coreAt_mono {p i j : ℕ} (f : G →* G)
    (hf : pSeries G p i ≤ (pSeries G p j).comap f) :
    coreAt G p (i+1) ≤ (coreAt G p (j+1)).comap f := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := Subgroup.mem_map.mp hx
  let t : pSeries G p i →* pSeries G p j :=
    (f.comp (pSeries G p i).subtype).codRestrict _ (fun g => hf g.property)
  exact Subgroup.mem_map.mpr ⟨t a,rationalKernel_functorial t ha,rfl⟩

instance coreAt_characteristic (G : Type u) [Group G] (p n : ℕ) :
    (coreAt G p n).Characteristic := by
  apply Subgroup.characteristic_iff_le_comap.mpr
  intro e
  cases n with
  | zero => exact fun _ _ => Subgroup.mem_top _
  | succ i => exact coreAt_mono e.toMonoidHom (pSeries_functorial p _ i)

theorem coreAt_antitone (p : ℕ) : Antitone (coreAt G p) := by
  apply antitone_nat_of_succ_le
  intro i
  cases i with
  | zero => exact le_top
  | succ j => exact coreAt_mono (MonoidHom.id G) (pStep_le p _)

theorem tower_exists [Group.FG G] [Nontrivial G] {r p : ℕ}
    (h : IsParafree G r) (hp : p.Prime) (hr : ResiduallyP G p) :
    ∃ T : Tower G, T.H = pSeries G p ∧ T.N = coreAt G p := by
  classical
  let U := pSeries G p
  let d (i : ℕ) := bettiOne (U i)
  let e (i : ℕ) := Classical.choice (h.series_rational_quotient hp i)
  let c (i : ℕ) (g : U i) := (e i (QuotientGroup.mk' (rationalKernel (U i)) g)).toAdd
  let w (i : ℕ) (x : G) (n : ℕ) :=
    if h : x ∈ U i then if hn : n < d i then c i ⟨x,h⟩ ⟨n,hn⟩ else 0 else 0
  have he (i : ℕ) : coreAt G p i ≤ U i := by
    cases i with
    | zero => exact le_rfl
    | succ j => exact h.series_rational hp j
  refine ⟨⟨U,coreAt G p,fun i => inferInstance,fun i => inferInstance,
    h.series_finiteIndex hp,rfl,pSeries_antitone G p,coreAt_antitone p,
    he,?_,w,?_,?_⟩,rfl,rfl⟩
  · intro x hx
    by_contra! hmem
    have hh := Subgroup.mem_iInf.mpr fun i => he i (hmem i)
    rw [show (⨅ i, U i) = ⊥ from hr.iInf_pSeries hp,Subgroup.mem_bot] at hh
    exact hx hh
  · intro i x hx y hy
    have hm : c i ⟨x*y,(U i).mul_mem hx hy⟩ = c i ⟨x,hx⟩ + c i ⟨y,hy⟩ := by
      change c i ((⟨x,hx⟩ : U i) * ⟨y,hy⟩) = _
      unfold c
      rw [map_mul,map_mul]
      rfl
    funext n
    by_cases hn : n < d i
    · simp [w,hx,hy,(U i).mul_mem hx hy,hn,hm]
    simp [w,hx,hy,(U i).mul_mem hx hy,hn]
  · intro i x hx
    have hc : w i x = 0 ↔ c i ⟨x,hx⟩ = 0 := by
      constructor
      · intro hz
        funext n
        simpa [w,hx,show n.val < d i from n.isLt] using congrFun hz n.val
      intro hz
      funext n
      simp [w,hx,hz]
    rw [hc,mem_coreAt hx]
    change e i (QuotientGroup.mk' (rationalKernel (U i)) ⟨x,hx⟩) = 1 ↔ _
    rw [map_eq_one_iff _ (e i).injective]
    exact QuotientGroup.eq_one_iff _

end Parafree.Fractions
