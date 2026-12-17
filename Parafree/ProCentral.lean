module

public import Parafree.ProResidual
import Lean.Elab.Tactic.Omega

/-!
# A finite projection detecting x is injective on its whole centralizer
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {p : ℕ}

open Magnus

variable {α : Type u} {r t : ℕ}

theorem induced_factor {A : Type w} [Group A] {f : G →* A} {g : G →* Q}
    {k : Q →* A} (h : k.comp g = f) (x : Completion G) :
    induced k (induced g x) = induced f x := by
  apply coord_ext
  intro i
  obtain ⟨a,ha⟩ := approx x i
  rw [proj_induced,proj_induced,proj_induced,ha i le_rfl,onStage_quot,onStage_quot,
    onStage_quot,← MonoidHom.comp_apply k g,h]

theorem common_projection (f : FreeGroup α →* F r) (g : FreeGroup α →* F t) :
    ∃ (h : FreeGroup α →* F (r+t)) (l : F (r+t) →* F r) (k : F (r+t) →* F t),
      l.comp h = f ∧ k.comp h = g := by
  let i : F r →* F (r+t) := FreeGroup.lift (fun b => FreeGroup.of (Fin.castAdd t b))
  let j : F t →* F (r+t) := FreeGroup.lift (fun c => FreeGroup.of (Fin.natAdd r c))
  let l : F (r+t) →* F r := FreeGroup.lift
    (Fin.addCases (motive := fun _ => F r) FreeGroup.of (fun _ => 1))
  let k : F (r+t) →* F t := FreeGroup.lift
    (Fin.addCases (motive := fun _ => F t) (fun _ => 1) FreeGroup.of)
  have li : l.comp i = MonoidHom.id _ := FreeGroup.ext_hom _ _ (by simp [l,i])
  have lj : l.comp j = 1 := FreeGroup.ext_hom _ _ (by simp [l,j])
  have ki : k.comp i = 1 := FreeGroup.ext_hom _ _ (by simp [k,i])
  have kj : k.comp j = MonoidHom.id _ := FreeGroup.ext_hom _ _ (by simp [k,j])
  let h : FreeGroup α →* F (r+t) :=
    FreeGroup.lift (fun x => i (f (FreeGroup.of x)) * j (g (FreeGroup.of x)))
  refine ⟨h,l,k,FreeGroup.ext_hom _ _ ?_,FreeGroup.ext_hom _ _ ?_⟩
  · intro x
    simp only [MonoidHom.comp_apply,h,FreeGroup.lift_apply_of,map_mul]
    rw [← MonoidHom.comp_apply,← MonoidHom.comp_apply l j,li,lj]
    simp
  · intro x
    simp only [MonoidHom.comp_apply,h,FreeGroup.lift_apply_of,map_mul]
    rw [← MonoidHom.comp_apply,← MonoidHom.comp_apply k j,ki,kj]
    simp

theorem cyclic_inj [IsCyclic G] (hq : ∀ p : ℕ, p.Prime → ResiduallyP Q p)
    (f : G →* Q) {x : G} (hx : f x ≠ 1) : Function.Injective f := by
  obtain ⟨a,ha⟩ : ∃ a : G, ∀ b : G, b ∈ Subgroup.zpowers a := IsCyclic.exists_generator
  have hn : f a ≠ 1 := by
    obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp (ha x)
    exact fun h => hx (by rw [← hm,map_zpow,h,one_zpow])
  rw [← MonoidHom.ker_eq_bot_iff]
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro y hy
  obtain ⟨m,rfl⟩ := Subgroup.mem_zpowers_iff.mp (ha y)
  rw [MonoidHom.mem_ker,map_zpow] at hy
  cases m with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast,zpow_natCast] at hy ⊢
    cases m with
    | zero => exact pow_zero _
    | succ m => exact (hn (eq_one_of_pow_eq_one_of_residually_all_primes hq
        (Nat.succ_pos _) hy)).elim
  | negSucc m =>
    rw [zpow_negSucc,inv_eq_one] at hy
    exact (hn (eq_one_of_pow_eq_one_of_residually_all_primes hq (Nat.succ_pos _) hy)).elim

abbrev Cent (x : G) := Subgroup.centralizer ({x} : Set G)

def onCent (f : G →* Q) (x : G) : Cent x →* Cent (f x) :=
  (f.comp (Cent x).subtype).codRestrict _ (fun y =>
    Subgroup.mem_centralizer_singleton_iff.mpr (by
      change f y.val * f x = f x * f y.val
      rw [← map_mul,← map_mul,Subgroup.mem_centralizer_singleton_iff.mp y.property]))

theorem cyclic_kernel (hQ : ∀ p : ℕ, p.Prime → ResiduallyP Q p)
    {x y : G} (hc : IsCyclic (Cent x)) (h : y * x = x * y)
    (f : G →* Q) (hx : f x ≠ 1) (hy : f y = 1) : y = 1 := by
  let a : Cent x := ⟨x,Subgroup.mem_centralizer_singleton_iff.mpr rfl⟩
  let b : Cent x := ⟨y,Subgroup.mem_centralizer_singleton_iff.mpr h⟩
  have hm := cyclic_inj hQ (f.comp (Cent x).subtype) (x := a) hx
  exact congrArg Subtype.val (show b = 1 from hm (hy.trans (map_one _).symm))

theorem proj_cent_inj {x : Completion (FreeGroup α)} {f : FreeGroup α →* F r}
    (hx : induced f x ≠ 1) : Function.Injective (onCent (induced f) x) := by
  rw [← MonoidHom.ker_eq_bot_iff]
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro y hy
  apply Subtype.ext
  change y.val = 1
  by_contra hn
  obtain ⟨t,g,hg⟩ := finite_projection hn
  obtain ⟨h,l,k,hl,hk⟩ := common_projection f g
  have h₁ : induced l (induced h x) ≠ 1 := (induced_factor hl x).symm ▸ hx
  have h₂ : induced h x ≠ 1 := fun e => h₁ (by rw [e,map_one])
  have hc := (finite_rank_parafree (r+t)).cyclic_centralizers _ h₂
  have hm : induced h y.val * induced h x = induced h x * induced h y.val := by
    rw [← map_mul,← map_mul,Subgroup.mem_centralizer_singleton_iff.mp y.property]
  have h₃ : induced l (induced h y.val) = 1 :=
    (induced_factor hl _).trans (congrArg Subtype.val (MonoidHom.mem_ker.mp hy))
  have he := cyclic_kernel (residual _) hc hm (induced l) h₁ h₃
  apply hg
  rw [← induced_factor hk,he,map_one]

theorem cyclic_centralizers (x : Completion (FreeGroup α)) (hx : x ≠ 1) :
    IsCyclic (Cent x) := by
  obtain ⟨r,f,hf⟩ := finite_projection hx
  let _ := (finite_rank_parafree r).cyclic_centralizers _ hf
  exact isCyclic_of_injective _ (proj_cent_inj hf)

theorem cyclic_sub {e : G →* Completion (FreeGroup α)} (he : Function.Injective e)
    (x : G) (hx : x ≠ 1) : IsCyclic (Cent x) := by
  let _ := cyclic_centralizers (e x) (fun h => hx (he (h.trans (map_one e).symm)))
  exact isCyclic_of_injective (onCent e x) (fun _ _ h => Subtype.ext (he (congrArg Subtype.val h)))

end Parafree.Pro
