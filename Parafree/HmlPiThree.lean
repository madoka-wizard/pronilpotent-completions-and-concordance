module

public import Parafree.HmlHurewicz
public import Parafree.HmlSimplicialGroups
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Parafree.HmlWhiteheadMap
public import Parafree.HmlHigher
public import Parafree.HmlGamma
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Choosing commutator representatives for spherical two-simplices
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Triangle

variable {X : ℕ → Type} [∀ n, Group (X n)] [Simplicial X] {n : ℕ}

def clean (i : ℕ) : Ab (X 2) →+ Ab (X 2) :=
  AddMonoidHom.id _ - (degen i).comp (face (i+1))

def pr : Ab (X 2) →+ Ab (X 2) := (clean 0).comp (clean 1)

theorem clean_apply (i : ℕ) (x : X 2) :
    clean i (ab x) = ab x - ab (s i (d (i+1) x)) := by
  simp only [clean,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,
    AddMonoidHom.comp_apply,degen,face,abMap_apply]

theorem pr_ab (x : X 2) : pr (ab x) =
    (ab x - ab (s 0 (d 1 x))) -
    (ab (s 1 (d 2 x)) - ab (s 0 (d 1 (s 1 (d 2 x))))) := by
  rw [pr,AddMonoidHom.comp_apply,clean_apply,map_sub,clean_apply,clean_apply]

theorem pr_cycle {x : X 2} (hx : x ∈ Z X 2) : pr (ab x) = ab x := by
  simp [pr_ab,mem_Z.mp hx 1 (by decide),mem_Z.mp hx 2 le_rfl]

theorem pr_degen₀ (x : X 1) : pr (ab (s 0 x)) = 0 := by
  rw [pr_ab,ds_one,ds_gt (show 0 < 1 by decide) le_rfl,
    ds (show 1 ≤ 1 by decide),ss (i := 0) (j := 0) le_rfl le_rfl]
  abel

theorem pr_degen₁ (x : X 1) : pr (ab (s 1 x)) = 0 := by
  rw [pr,AddMonoidHom.comp_apply,clean_apply,ds' (show 1 ≤ 1 by decide),sub_self,map_zero]

theorem pr_bd (y : X 3) : pr (bd X 2 (ab y)) =
    pr (ab (d 0 y)) - (pr (ab (d 1 y)) - (pr (ab (d 2 y)) - pr (ab (d 3 y)))) := by
  rw [bd_ab,alt_tail 3,alt_tail 2,alt_tail 1,alt_tail 0,alt_zero,sub_zero]
  simp only [map_sub]

theorem pr_bd_s (x : X 2) {i : ℕ} (hi : i ≤ 2) : pr (bd X 2 (ab (s i x))) = 0 := by
  rw [pr_bd]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · rw [ds_zero,ds_one,ds_gt (show 0 < 1 by decide) (by decide),
      ds_gt (show 0 < 2 by decide) (by decide),pr_degen₀,pr_degen₀]
    abel
  · rw [ds_lt (i := 0) (j := 0) le_rfl (by decide),ds (show 1 ≤ 2 by decide),
      ds' (show 1 ≤ 2 by decide),ds_gt (show 1 < 2 by decide) le_rfl,
      pr_degen₀,pr_degen₁]
    abel
  · rw [ds_lt (i := 0) (j := 1) (by decide) le_rfl,ds_lt (i := 1) (j := 1) le_rfl le_rfl,
      ds (show 2 ≤ 2 by decide),ds' (show 2 ≤ 2 by decide),pr_degen₁,pr_degen₁]
    abel

def kill (i : ℕ) (y : X 3) := y * (s i (d (i+1) y))⁻¹

theorem pr_kill {i : ℕ} (hi : i ≤ 2) (y : X 3) :
    pr (bd X 2 (ab (kill i y))) = pr (bd X 2 (ab y)) := by
  rw [kill,ab_mul,ab_inv,map_add,map_neg,map_add,map_neg,pr_bd_s _ hi,neg_zero,add_zero]

theorem killed {i : ℕ} (hi : i ≤ 2) (y : X 3) : d (i+1) (kill i y) = 1 := by
  rw [kill,map_mul,map_inv,ds' hi,mul_inv_cancel]

theorem preserve {i j : ℕ} (h : i < j) (hi : i ≤ 1) {y : X 3} (hy : d (j+1) y = 1) :
    d (j+1) (kill i y) = 1 := by
  rw [kill,map_mul,map_inv,ds_gt h hi,← dd (Nat.succ_le_of_lt h),hy,map_one,map_one,inv_one,
    one_mul]

theorem normalized (y : X 3) : ∃ t : X 3, t ∈ N X 2 ∧ ab (d 0 t) = pr (bd X 2 (ab y)) := by
  let t := kill 0 (kill 1 (kill 2 y))
  have ht : t ∈ N X 2 := by
    refine mem_N.mpr fun i hi => ?_
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · exact killed (by decide) _
    · exact preserve (by decide) (by decide) (killed (by decide) _)
    · exact preserve (by decide) (by decide) (preserve (by decide) le_rfl (killed le_rfl y))
  have hz : d 0 t ∈ B X 2 := ⟨t,ht,rfl⟩
  refine ⟨t,ht,?_⟩
  rw [← pr_cycle (B_le X 2 hz),← bd_N ht]
  unfold t
  rw [pr_kill (by decide),pr_kill (by decide),pr_kill le_rfl]

theorem comm_representative (h : ExactAt X 1) {z : X 2} (hz : z ∈ Z X 2) :
    ∃ x : X 2, x ∈ Z X 2 ∧ ab x = 0 ∧ q x = q z := by
  obtain ⟨b,hb⟩ := h (ab z) (bd_cycle hz)
  obtain ⟨y,rfl⟩ := ab_surjective b
  obtain ⟨t,ht,he⟩ := normalized y
  have hw : d 0 t ∈ B X 2 := ⟨t,ht,rfl⟩
  refine ⟨z * (d 0 t)⁻¹,(Z X 2).mul_mem hz ((Z X 2).inv_mem (B_le _ _ hw)),?_,?_⟩
  · rw [ab_mul,ab_inv,he,hb,pr_cycle hz,add_neg_cancel]
  · rw [map_mul,map_inv,q_one.mpr hw,inv_one,mul_one]

end Triangle

end Parafree.Pro.Homology.Kan

end

/-!
## Filling a horn, with homomorphic choices on a free domain
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

variable {X : ℕ → Type} [∀ n, Group (X n)] [Simplicial X] {n : ℕ}

def Compatible (k : ℕ) (f : ℕ → X (n+1)) : Prop :=
  ∀ i j, i ≤ j → j ≤ n+1 → i ≠ k → j+1 ≠ k → d i (f (j+1)) = d j (f i)

variable {k : ℕ} {f : ℕ → X (n+1)}

theorem before (hk : k ≤ n+2) (h : Compatible k f) {i : ℕ} (hi : i ≤ k) :
    ∃ x : X (n+2), ∀ j, j < i → d j x = f j := by
  induction i with
  | zero => exact ⟨1,by intro j hj; omega⟩
  | succ i ih =>
    obtain ⟨x,hx⟩ := ih (by omega)
    refine ⟨x * s i ((d i x)⁻¹ * f i),fun j hj => ?_⟩
    rw [map_mul]
    by_cases hj' : j = i
    · subst j
      rw [ds (show i ≤ n+1 by omega),mul_inv_cancel_left]
    cases i with
    | zero => omega
    | succ i =>
      have lt : j ≤ i := by omega
      rw [ds_lt lt (by omega),map_mul,map_inv,dd lt,h j i lt (by omega)
        (by omega) (by omega),hx j (by omega),inv_mul_cancel,map_one,mul_one]

theorem following (hk : k ≤ n+2) (h : Compatible k f) {i : ℕ} (hi : k+i ≤ n+2) :
    ∃ x : X (n+2), ∀ j, j ≤ n+2 → j < k ∨ n+2 < j+i → d j x = f j := by
  induction i with
  | zero =>
    obtain ⟨x,hx⟩ := before hk h le_rfl
    exact ⟨x,fun j hj hc => hx j (by omega)⟩
  | succ i ih =>
    obtain ⟨x,hx⟩ := ih (by omega)
    obtain ⟨l,hl'⟩ : ∃ l, l+i = n+1 := ⟨n+1-i,by omega⟩
    have hl : l ≤ n+1 := by omega
    refine ⟨x * s l ((d (l+1) x)⁻¹ * f (l+1)),fun j hj hc => ?_⟩
    rw [map_mul]
    by_cases hj' : j = l+1
    · subst j
      rw [ds' hl,mul_inv_cancel_left]
    by_cases hjk : j < k
    · cases l with
      | zero => omega
      | succ l =>
        rw [ds_lt (show j ≤ l by omega) (by omega),map_mul,map_inv,
          dd (show j ≤ l+1 by omega),h j (l+1) (by omega) hl (by omega) (by omega),
          hx j hj (.inl hjk),inv_mul_cancel,map_one,mul_one]
    cases j with
    | zero => omega
    | succ j =>
      have hjl : l < j := by omega
      rw [ds_gt hjl (by omega),map_mul,map_inv,← dd (Nat.succ_le_of_lt hjl),
        ← h (l+1) j (by omega) (by omega) (by omega) (by omega),hx _ hj (.inr (by omega)),
        inv_mul_cancel,map_one,mul_one]

theorem fill (hk : k ≤ n+2) (h : Compatible k f) :
    ∃ x : X (n+2), ∀ j, j ≤ n+2 → j ≠ k → d j x = f j := by
  obtain ⟨x,hx⟩ := following hk h (i := n+2-k) (by omega)
  exact ⟨x,fun j hj hc => hx j hj (by omega)⟩

theorem hom_fill {G : Type} [Group G] [IsFreeGroup G]
    (hk : k ≤ n+2) (f : ℕ → G →* X (n+1)) (h : ∀ a, Compatible k (fun i => f i a)) :
    ∃ v : G →* X (n+2), ∀ j, j ≤ n+2 → j ≠ k → ∀ a, d j (v a) = f j a := by
  choose t ht using fun a => fill hk (h a)
  let v := IsFreeGroup.lift (fun i : IsFreeGroup.Generators G => t (IsFreeGroup.of i))
  refine ⟨v,fun j hj hj' => ?_⟩
  have he : (d j).comp v = f j := by
    apply IsFreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply,show v = IsFreeGroup.lift _ from rfl,IsFreeGroup.lift_of]
    exact ht _ j hj hj'
  exact DFunLike.congr_fun he

theorem adjacent {i : ℕ} (hi : i ≤ n+1) {x : X (n+2)}
    (h : ∀ j, j ≤ n+2 → j ≠ i → j ≠ i+1 → d j x = 1)
    (hy : d (i+1) x ∈ Z X (n+1)) :
    q (d i x) = q (d (i+1) x) := by
  let y := d (i+1) x
  let z := x * (s i y)⁻¹
  have he : d i z = d i x * y⁻¹ := by simp only [z,map_mul,map_inv,ds hi]
  apply mul_inv_eq_one.mp
  rw [← map_inv,← map_mul,← he]
  apply single_face (by omega)
  intro j hj hn
  rw [show z = x * (s i y)⁻¹ from rfl,map_mul,map_inv]
  by_cases hv : j = i+1
  · subst j
    rw [ds' hi]
    exact mul_inv_cancel _
  rw [h _ hj hn hv,one_mul]
  have hy' : y ∈ Z X (n+1) := hy
  by_cases hl : j < i
  · cases i with
    | zero => omega
    | succ i =>
      rw [ds_lt (show j ≤ i by omega) (by omega),mem_Z.mp hy' _ (by omega),map_one,inv_one]
  cases j with
  | zero => omega
  | succ j =>
    rw [ds_gt (show i < j by omega) (by omega),mem_Z.mp hy' _ (by omega),map_one,inv_one]

theorem cycles_of_eq {x y : X n} (h : q x = q y) (hy : y ∈ Z X n) : x ∈ Z X n := by
  have ht := B_le X n ((q_one (x := x * y⁻¹)).mp (by rw [map_mul,map_inv,h,mul_inv_cancel]))
  simpa only [inv_mul_cancel_right] using (Z X n).mul_mem ht hy

end Parafree.Pro.Homology.Kan

end

/-!
## Low-dimensional homomorphic fillers with the prescribed missing face
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

variable {X : ℕ → Type} [∀ n, Group (X n)] [Simplicial X] {n : ℕ}

variable {G : Type} [Group G] [IsFreeGroup G]

theorem horn21 (x0 x2 : G →* X 1)
    (h02 : ∀ a, d 0 (x2 a) = d 1 (x0 a)) :
    ∃ t : G →* X 2, (∀ a, d 0 (t a) = x0 a) ∧ (∀ a, d 2 (t a) = x2 a) := by
  let f : ℕ → G →* X 1
    | 0 => x0
    | 2 => x2
    | _ => 1
  have he (a : G) : Compatible (n := 0) 1 (fun i => f i a) := by
    intro i j hij hj hi hj'
    rcases (show (i = 0 ∧ j = 1) by omega) with ⟨rfl,rfl⟩
    · exact h02 a
  obtain ⟨t,ht⟩ := hom_fill (by decide : 1 ≤ 0+2) f he
  exact ⟨t,ht 0 (by decide) (by decide),ht 2 (by decide) (by decide)⟩

theorem horn20 (x1 x2 : G →* X 1)
    (h12 : ∀ a, d 1 (x2 a) = d 1 (x1 a)) :
    ∃ t : G →* X 2, (∀ a, d 1 (t a) = x1 a) ∧ (∀ a, d 2 (t a) = x2 a) := by
  let f : ℕ → G →* X 1
    | 1 => x1
    | 2 => x2
    | _ => 1
  have he (a : G) : Compatible (n := 0) 0 (fun i => f i a) := by
    intro i j hij hj hi hj'
    rcases (show (i = 1 ∧ j = 1) by omega) with ⟨rfl,rfl⟩
    · exact h12 a
  obtain ⟨t,ht⟩ := hom_fill (by decide : 0 ≤ 0+2) f he
  exact ⟨t,ht 1 (by decide) (by decide),ht 2 (by decide) (by decide)⟩

theorem horn32 (x0 x1 x3 : G →* X 2)
    (h01 : ∀ a, d 0 (x1 a) = d 0 (x0 a))
    (h03 : ∀ a, d 0 (x3 a) = d 2 (x0 a))
    (h13 : ∀ a, d 1 (x3 a) = d 2 (x1 a)) :
    ∃ t : G →* X 3, (∀ a, d 0 (t a) = x0 a) ∧ (∀ a, d 1 (t a) = x1 a) ∧ (∀ a, d 3 (t a) = x3 a) := by
  let f : ℕ → G →* X 2
    | 0 => x0
    | 1 => x1
    | 3 => x3
    | _ => 1
  have he (a : G) : Compatible (n := 1) 2 (fun i => f i a) := by
    intro i j hij hj hi hj'
    rcases (show (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 2) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h01 a
    · exact h03 a
    · exact h13 a
  obtain ⟨t,ht⟩ := hom_fill (by decide : 2 ≤ 1+2) f he
  exact ⟨t,ht 0 (by decide) (by decide),ht 1 (by decide) (by decide),ht 3 (by decide) (by decide)⟩

theorem horn31 (x0 x2 x3 : G →* X 2)
    (h02 : ∀ a, d 0 (x2 a) = d 1 (x0 a))
    (h03 : ∀ a, d 0 (x3 a) = d 2 (x0 a))
    (h23 : ∀ a, d 2 (x3 a) = d 2 (x2 a)) :
    ∃ t : G →* X 3, (∀ a, d 0 (t a) = x0 a) ∧ (∀ a, d 2 (t a) = x2 a) ∧ (∀ a, d 3 (t a) = x3 a) := by
  let f : ℕ → G →* X 2
    | 0 => x0
    | 2 => x2
    | 3 => x3
    | _ => 1
  have he (a : G) : Compatible (n := 1) 1 (fun i => f i a) := by
    intro i j hij hj hi hj'
    rcases (show (i = 0 ∧ j = 1) ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 2) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h02 a
    · exact h03 a
    · exact h23 a
  obtain ⟨t,ht⟩ := hom_fill (by decide : 1 ≤ 1+2) f he
  exact ⟨t,ht 0 (by decide) (by decide),ht 2 (by decide) (by decide),ht 3 (by decide) (by decide)⟩

theorem horn30 (x1 x2 x3 : G →* X 2)
    (h12 : ∀ a, d 1 (x2 a) = d 1 (x1 a))
    (h13 : ∀ a, d 1 (x3 a) = d 2 (x1 a))
    (h23 : ∀ a, d 2 (x3 a) = d 2 (x2 a)) :
    ∃ t : G →* X 3, (∀ a, d 1 (t a) = x1 a) ∧ (∀ a, d 2 (t a) = x2 a) ∧ (∀ a, d 3 (t a) = x3 a) := by
  let f : ℕ → G →* X 2
    | 1 => x1
    | 2 => x2
    | 3 => x3
    | _ => 1
  have he (a : G) : Compatible (n := 1) 0 (fun i => f i a) := by
    intro i j hij hj hi hj'
    rcases (show (i = 1 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 2) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h12 a
    · exact h13 a
    · exact h23 a
  obtain ⟨t,ht⟩ := hom_fill (by decide : 0 ≤ 1+2) f he
  exact ⟨t,ht 1 (by decide) (by decide),ht 2 (by decide) (by decide),ht 3 (by decide) (by decide)⟩

end Parafree.Pro.Homology.Kan

end

/-!
## Contracting the vertices by homomorphisms through the one-skeleton
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Shrink

variable {X : ℕ → Type} [∀ n, Group (X n)] [Simplicial X] {n : ℕ}

variable (X) in
structure Edges where
  h : X 0 →* X 1
  h0 (a) : d 0 (h a) = 1
  h1 (a) : d 1 (h a) = a
  u : X 1 →* X 2
  v : X 1 →* X 2
  v0 (a) : d 0 (v a) = h (d 0 a)
  v2 (a) : d 2 (v a) = a
  u1 (a) : d 1 (u a) = d 1 (v a)
  u2 (a) : d 2 (u a) = h (d 1 a)

theorem vertex [IsFreeGroup (X 0)] (p : Paths X) :
    ∃ h : X 0 →* X 1, (∀ a, d 0 (h a) = 1) ∧ (∀ a, d 1 (h a) = a) := by
  let h := IsFreeGroup.lift (fun i : IsFreeGroup.Generators (X 0) => p.back (IsFreeGroup.of i))
  have h₀ : (d 0).comp h = 1 := by
    apply IsFreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply,show h = IsFreeGroup.lift _ from rfl,IsFreeGroup.lift_of]
    exact p.back0 _
  have h₁ : (d 1).comp h = MonoidHom.id _ := by
    apply IsFreeGroup.ext_hom
    intro i
    rw [MonoidHom.comp_apply,show h = IsFreeGroup.lift _ from rfl,IsFreeGroup.lift_of]
    exact p.back1 _
  exact ⟨h,DFunLike.congr_fun h₀,DFunLike.congr_fun h₁⟩

theorem edges [IsFreeGroup (X 0)] [IsFreeGroup (X 1)] (p : Paths X) : Nonempty (Edges X) := by
  obtain ⟨h,h₀,h₁⟩ := vertex p
  obtain ⟨v,hv,ht⟩ := horn21 (h.comp (d 0)) (MonoidHom.id _) (fun a => (h₁ _).symm)
  change ∀ a, d 2 (v a) = a at ht
  have he (a : X 1) : d 1 (h (d 1 a)) = d 1 (d 1 (v a)) := by
    rw [h₁,← dd (show 1 ≤ 1 by decide),ht]
  obtain ⟨u,hu,hs⟩ := horn20 ((d 1).comp v) (h.comp (d 1)) he
  exact ⟨⟨h,h₀,h₁,u,v,hv,ht,hu,hs⟩⟩

theorem reduced (e : Edges X) (x : X 1) : d 0 (e.u x) ∈ Z X 1 := by
  refine mem_Z.mpr fun i hi => ?_
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · rw [← dd (show 0 ≤ 0 by decide),e.u1,dd (show 0 ≤ 0 by decide),e.v0,e.h0]
  · rw [← dd (show 0 ≤ 1 by decide),e.u2,e.h0]

end Shrink

end Parafree.Pro.Homology.Kan

end

/-!
## A homomorphic contraction of vertices preserving the class of every two-sphere
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Shrink

variable {X : ℕ → Type} [∀ n, Group (X n)] [Simplicial X] {n : ℕ}

structure Faces (e : Edges X) where
  a : X 2 →* X 3
  b : X 2 →* X 3
  c : X 2 →* X 3
  c0 (x) : d 0 (c x) = e.v (d 0 x)
  c1 (x) : d 1 (c x) = e.v (d 1 x)
  c3 (x) : d 3 (c x) = x
  b0 (x) : d 0 (b x) = e.u (d 0 x)
  b2 (x) : d 2 (b x) = d 2 (c x)
  b3 (x) : d 3 (b x) = e.v (d 2 x)
  a1 (x) : d 1 (a x) = d 1 (b x)
  a2 (x) : d 2 (a x) = e.u (d 1 x)
  a3 (x) : d 3 (a x) = e.u (d 2 x)

theorem faces [IsFreeGroup (X 2)] (e : Edges X) : Nonempty (Faces e) := by
  have hc (x : X 2) : d 0 (e.v (d 1 x)) = d 0 (e.v (d 0 x)) := by
    rw [e.v0,e.v0,dd (show 0 ≤ 0 by decide)]
  obtain ⟨c,c0,c1,c3⟩ := horn32 (e.v.comp (d 0)) (e.v.comp (d 1)) (MonoidHom.id _)
    hc (fun x => (e.v2 _).symm) (fun x => (e.v2 _).symm)
  simp only [MonoidHom.comp_apply,MonoidHom.id_apply] at c0 c1 c3
  have hb (x : X 2) : d 0 (d 2 (c x)) = d 1 (e.u (d 0 x)) := by
    rw [dd (show 0 ≤ 1 by decide),c0,e.u1]
  have hb' (x : X 2) : d 0 (e.v (d 2 x)) = d 2 (e.u (d 0 x)) := by
    rw [e.v0,e.u2,dd (show 0 ≤ 1 by decide)]
  have hb'' (x : X 2) : d 2 (e.v (d 2 x)) = d 2 (d 2 (c x)) := by
    rw [e.v2,← dd (show 2 ≤ 2 by decide),c3]
  obtain ⟨b,b0,b2,b3⟩ := horn31 (e.u.comp (d 0)) ((d 2).comp c) (e.v.comp (d 2))
    hb hb' hb''
  simp only [MonoidHom.comp_apply] at b0 b2 b3
  have ha (x : X 2) : d 1 (e.u (d 1 x)) = d 1 (d 1 (b x)) := by
    rw [e.u1,← dd (show 1 ≤ 1 by decide),b2,dd (show 1 ≤ 1 by decide),c1]
  have ha' (x : X 2) : d 1 (e.u (d 2 x)) = d 2 (d 1 (b x)) := by
    rw [e.u1,← dd (show 1 ≤ 2 by decide),b3]
  have ha'' (x : X 2) : d 2 (e.u (d 2 x)) = d 2 (e.u (d 1 x)) := by
    rw [e.u2,e.u2,dd (show 1 ≤ 1 by decide)]
  obtain ⟨a,a1,a2,a3⟩ := horn30 ((d 1).comp b) (e.u.comp (d 1)) (e.u.comp (d 2)) ha ha' ha''
  exact ⟨⟨a,b,c,c0,c1,c3,b0,b2,b3,a1,a2,a3⟩⟩

namespace Faces

variable {e : Edges X} (f : Faces e)

def move : X 2 →* ModB X 2 := q.comp ((d 0).comp f.a)

theorem face₁ (x : X 2) : Triangle.D 1 (by decide) (f.move x) ∈ Z X 1 := by
  change d 1 (d 0 (f.a x)) ∈ Z X 1
  rw [← dd (show 0 ≤ 1 by decide),f.a2]
  exact reduced e _

theorem face₂ (x : X 2) : Triangle.D 2 (by decide) (f.move x) ∈ Z X 1 := by
  change d 2 (d 0 (f.a x)) ∈ Z X 1
  rw [← dd (show 0 ≤ 2 by decide),f.a3]
  exact reduced e _

theorem same {x : X 2} (hx : x ∈ Z X 2) : f.move x = q x := by
  have h := mem_Z.mp hx
  have hc : q (d 2 (f.c x)) = q (d 3 (f.c x)) := by
    refine adjacent le_rfl (fun i hi h₁ h₂ => ?_) (by rw [f.c3]; exact hx)
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [f.c0,h 0 (by decide),map_one]
    · rw [f.c1,h 1 (by decide),map_one]
  rw [f.c3,← f.b2] at hc
  have hb : q (d 1 (f.b x)) = q (d 2 (f.b x)) := by
    refine adjacent (by decide) (fun i hi h₁ h₂ => ?_) (cycles_of_eq hc hx)
    rcases (show i = 0 ∨ i = 3 by omega) with rfl|rfl
    · rw [f.b0,h 0 (by decide),map_one]
    · rw [f.b3,h 2 le_rfl,map_one]
  rw [← f.a1] at hb
  have ha : q (d 0 (f.a x)) = q (d 1 (f.a x)) := by
    refine adjacent (by decide) (fun i hi h₁ h₂ => ?_) (cycles_of_eq (hb.trans hc) hx)
    rcases (show i = 2 ∨ i = 3 by omega) with rfl|rfl
    · rw [f.a2,h 1 (by decide),map_one]
    · rw [f.a3,h 2 le_rfl,map_one]
  exact ha.trans (hb.trans hc)

end Faces

end Shrink

namespace Triangle

variable {X : ℕ → Type} [∀ n, Group (X n)] [Simplicial X] {n : ℕ}

variable [IsFreeGroup (X 0)] [IsFreeGroup (X 1)] [IsFreeGroup (X 2)]

theorem generate (p : Paths X) (h : ExactAt X 1) :
    (pair X).r.ker ≤ (pair X).generated := by
  obtain ⟨e⟩ := Shrink.edges p
  obtain ⟨f⟩ := Shrink.faces e
  intro z hz
  obtain ⟨v,hv⟩ := (j_range z).mpr hz
  obtain ⟨y,hy⟩ := cls_surj v.toMul
  obtain ⟨x,hx,ht,he⟩ := comm_representative h y.property
  apply generated_by_p f.move f.face₁ f.face₂ ht
  rw [f.same hx,he,← hv]
  exact congrArg Subtype.val hy

theorem whitehead_surj (p : Paths X) (h : ExactAt X 1) :
    Function.Surjective (ends X).whitehead :=
  (ends X).onto (generate p h)

end Triangle

end Parafree.Pro.Homology.Kan

end

/-!
## An integral Hopf invariant for the degree-three quadratic operation
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open scoped TensorProduct commutatorElement

namespace Triangle

variable {X : ℕ → Type} [∀ n, Group (X n)] [Simplicial X] {n : ℕ}

def tensor (A : Type) [AddCommGroup A] : A →+ A →+ Whitehead.T A :=
  AddMonoidHom.mk' (fun a => (TensorProduct.mk ℤ A A a).toAddMonoidHom)
    (fun a b => by
      apply AddMonoidHom.ext
      intro c
      exact TensorProduct.add_tmul _ _ _)

variable (l : Paths X)

def cup (x y : X 2) : Whitehead.T (GroupAt X 0) :=
  l.toClass (ab (d 2 x)) ⊗ₜ[ℤ] l.toClass (ab (d 0 y))

theorem cup_group : Surface.Closed (cup l) := by
  intro x y z
  simp only [cup,map_mul,ab_mul,map_add,TensorProduct.add_tmul,TensorProduct.tmul_add]
  abel

theorem cup_bd (x y : X 3) : alt 4 (fun i => cup l (d i x) (d i y)) = 0 := by
  have ha (a : X 2) : d 2 a = seg 0 1 a := by
    apply res_eq
    intro i hi
    simp [skip,offset,show i < 2 by omega]
  have hb (a : X 2) : d 0 a = seg 1 1 a := by
    apply res_eq
    intro i _
    simp [skip,offset,add_comm]
  simp only [cup,ha,hb]
  have h := seed_cocy l (AddMonoidHom.id _)
  exact cup_closed (tensor _) h h rfl x y

theorem cup_left {x : X 2} (hx : d 2 x = 1) (y : X 2) : cup l x y = 0 := by
  rw [cup,hx,ab_one,map_zero,TensorProduct.zero_tmul]

variable {l} {w' : X 2 → Whitehead.T (GroupAt X 0)} (hw : ProductLaw (cup l) w')

include hw in
theorem cup_sphere {x : X 2} (hx : x ∈ Z X 2) (y : X 2) :
    w' (x*y) = w' x + w' y := by
  rw [hw,cup_left l (mem_Z.mp hx 2 le_rfl),add_zero]

include hw in
theorem hopf_value (hc : Cocy w') :
    ∃ t : GroupAt X 1 →ₗ[ℤ] Whitehead.T (GroupAt X 0),
      ∀ a : Z X 2, t (Additive.ofMul (cls a)) = w' a.val := by
  let v : Additive (Z X 2) →+ Whitehead.T (GroupAt X 0) :=
    AddMonoidHom.mk' (fun x => w' x.toMul.val)
      (fun x y => cup_sphere hw x.toMul.property _)
  have he : w' 1 = 0 := by
    have ht := cup_sphere hw (Subgroup.one_mem (Z X 2)) 1
    rw [one_mul,eq_comm,add_eq_left] at ht
    exact ht
  have hv (x : Additive (Z X 2)) (hx : projClass x = 0) : v x = 0 :=
    cocycle_N hc he ((cls_one (x := x.toMul)).mp (congrArg Additive.toMul hx))
  exact ⟨Coeff.overZ (descendClass v hv),descendClass_val v hv⟩

def η (a : Z X 1) : X 2 := ⁅s 0 a.val,s 0 a.val * (s 1 a.val)⁻¹⁆

theorem eta_q (a : Z X 1) : q (η a) = (p a a).val := by
  rw [η,map_commutatorElement,map_mul,map_inv]
  rfl

theorem eta_cycle (a : Z X 1) : η a ∈ Z X 2 := by
  refine mem_Z.mpr fun i hi => ?_
  rw [← D_q i hi,eta_q]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
  · rw [← r_val,degree,commutatorElement_self]
    rfl
  · exact d₁ _
  · exact d₂ _

theorem whitehead_gamma (a : Z X 1) :
    (ends X).whitehead (Whitehead.gamma (Additive.ofMul (cls a))) =
      Additive.ofMul (cls ⟨η a,eta_cycle a⟩) := by
  apply (ends X).inj
  exact ((ends X).generator a).trans (Subtype.ext (eta_q a).symm)

include hw in
theorem eta_value (a : Z X 1) :
    w' (η a) = Whitehead.square (Additive.ofMul (cls a)) := by
  let x := s 0 a.val
  let y := x * (s 1 a.val)⁻¹
  have hx : d 2 x = 1 := by
    rw [show x = s 0 a.val from rfl,ds_gt (show 0 < 1 by decide) le_rfl,
      mem_Z.mp a.property 1 le_rfl,map_one]
  have hy : d 2 y = a.val⁻¹ := by
    rw [show y = x * (s 1 a.val)⁻¹ from rfl,map_mul,map_inv,hx,ds' le_rfl,one_mul]
  have hxy : cup l y x = -Whitehead.square (Additive.ofMul (cls a)) := by
    rw [cup,hy,show d 0 x = a.val from ds_zero _,ab_inv,map_neg,l.toClass_ab,
      l.transport_cycle,TensorProduct.neg_tmul]
    rfl
  have he := cup_sphere hw (eta_cycle a) (y*x)
  rw [show η a * (y*x) = x*y from Surface.vertex x y,hw,cup_left l hx,hw y x,hxy] at he
  exact (by
    calc
      w' (η a) = (w' x + w' y + 0) - (w' y + w' x +
          -Whitehead.square (Additive.ofMul (cls a))) := eq_sub_of_add_eq he.symm
      _ = _ := by abel)

include hw in
theorem hopf_composite (hc : Cocy w') :
    ∃ t : GroupAt X 1 →ₗ[ℤ] Whitehead.T (GroupAt X 0),
      t.comp (ends X).whitehead = Whitehead.canonical (GroupAt X 0) := by
  obtain ⟨t,ht⟩ := hopf_value hw hc
  refine ⟨t,Whitehead.gamma_ext fun v => ?_⟩
  obtain ⟨a,ha⟩ := cls_surj v.toMul
  have hv : Additive.ofMul (cls a) = v := congrArg Additive.ofMul ha
  rw [← hv,LinearMap.comp_apply,whitehead_gamma,ht,eta_value hw,Whitehead.canonical_gamma]

end Triangle

end Parafree.Pro.Homology.Kan

end

/-!
## Calculation of the third homotopy group over the integers
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace QuadraticMap

open Whitehead

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

def send (f : A →+ B) : Gamma A →ₗ[ℤ] Gamma B :=
  lift ((gamma_quadratic B).pre (Coeff.overZ f))

theorem send_gamma (f : A →+ B) (a : A) : send f (gamma a) = gamma (f a) :=
  lift_gamma _ _

theorem comp (f : A →+ B) (g : B →+ C) : (send g).comp (send f) = send (g.comp f) := by
  apply gamma_ext
  intro a
  rw [LinearMap.comp_apply,send_gamma,send_gamma,send_gamma,AddMonoidHom.comp_apply]

theorem cancel (e : A ≃+ B) (x : Gamma A) :
    send e.symm.toAddMonoidHom (send e.toAddMonoidHom x) = x := by
  have he : (send e.symm.toAddMonoidHom).comp (send e.toAddMonoidHom) = LinearMap.id := by
    apply gamma_ext
    intro a
    rw [LinearMap.comp_apply,send_gamma,send_gamma]
    exact congrArg gamma (e.symm_apply_apply a)
  exact DFunLike.congr_fun he x

def iso (e : A ≃+ B) : Gamma A ≃ₗ[ℤ] Gamma B :=
  { send e.toAddMonoidHom with
    invFun := send e.symm.toAddMonoidHom
    left_inv := cancel e
    right_inv := cancel e.symm }

theorem iso_gamma (e : A ≃+ B) (a : A) : iso e (gamma a) = gamma (e a) :=
  send_gamma _ _

theorem transport_tf [IsAddTorsionFree A] (e : B ≃+ A) : IsAddTorsionFree B := by
  constructor
  intro n hn x y h
  change n • x = n • y at h
  apply e.injective
  apply nsmul_right_injective hn
  change n • e x = n • e y
  rw [← map_nsmul,← map_nsmul,h]

end QuadraticMap

open Whitehead

namespace Triangle

variable {G α : Type} [Group G] {μ : α → G}

theorem hopf (l : Paths (Loop μ)) (h : ExactAt (Loop μ) 1) (k : ExactAt (Loop μ) 2) :
    ∃ t : GroupAt (Loop μ) 1 →ₗ[ℤ] Whitehead.T (GroupAt (Loop μ) 0),
      t.comp (ends (Loop μ)).whitehead = canonical (GroupAt (Loop μ) 0) := by
  have hf : Module.Free ℤ (Ab (Loop μ 1)) := Central.freeAb _
  have hf' : Module.Free ℤ (Ab (Loop μ 2)) := Central.freeAb _
  obtain ⟨w,hw⟩ := integrate (cup_group l)
  obtain ⟨z,hz,hc⟩ := correct h k (u := w) hw (cup_bd l)
  exact hopf_composite hz hc

theorem whitehead_iso [IsAddTorsionFree (GroupAt (Loop μ) 0)]
    (l : Paths (Loop μ)) (h : ExactAt (Loop μ) 1) (k : ExactAt (Loop μ) 2) :
    Function.Bijective (ends (Loop μ)).whitehead := by
  obtain ⟨t,ht⟩ := hopf l h k
  refine ⟨?_,whitehead_surj l h⟩
  intro x y he
  apply canonical_injective
  rw [← ht,LinearMap.comp_apply,LinearMap.comp_apply,he]

end Triangle

variable (α : Type) [Finite α]

theorem orr_whitehead : Function.Bijective (Triangle.ends (space α)).whitehead := by
  obtain ⟨e⟩ := orr_pi_two α
  have : IsAddTorsionFree (Surface.second ℤ (P α)) :=
    second_torsionFree (e := MonoidHom.id _) Function.injective_id (Surface.trivial ℤ _)
  have ht := QuadraticMap.transport_tf e.symm
  obtain ⟨p⟩ := paths_of_connected (orr_connected α)
  exact Triangle.whitehead_iso p (orr_exact α _ le_rfl) (orr_exact α _ (by decide))

/-- The isomorphism sends the universal quadratic class of a spherical edge
to the Hopf commutator of its two degeneracies, with the displayed convention. -/
def whiteheadIso : Gamma (higher α 0) ≃ₗ[ℤ] higher α 1 :=
  LinearEquiv.ofBijective _ (orr_whitehead α)

theorem whitehead_generator (a : Z (space α) 1) :
    whiteheadIso α (gamma (Additive.ofMul (cls a))) =
      Additive.ofMul (cls ⟨Triangle.η a,Triangle.eta_cycle a⟩) :=
  Triangle.whitehead_gamma a

theorem orr_pi_three :
    let A := Surface.second ℤ (P α)
    IsAddTorsionFree (higher α 1) ∧ Nonempty (higher α 1 ≃ₗ[ℤ] Gamma A) ∧
    ∃ i : Gamma A ≃ₗ[ℤ] fixed A, ∀ a : A, (i (gamma a)).val = square a := by
  have : IsAddTorsionFree (Surface.second ℤ (P α)) :=
    second_torsionFree (e := MonoidHom.id _) Function.injective_id (Surface.trivial ℤ _)
  obtain ⟨e⟩ := orr_pi_two α
  let t := (whiteheadIso α).symm.trans (QuadraticMap.iso e.symm)
  have h := gamma_tf (Surface.second ℤ (P α))
  exact ⟨QuadraticMap.transport_tf t.toAddEquiv,⟨t⟩,iso _,iso_gamma⟩

end Parafree.Pro.Homology.Kan

end
