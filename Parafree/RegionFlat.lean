module

public import Parafree.RegionPaths
import Lean.Elab.Tactic.Omega

/-!
# Every closed path of block changes has trivial transport
-/

@[expose] public section

namespace Parafree.Almost.World.Labels

universe u v w z

variable {G : Type u} [Group G] {V : Type v} [MulAction G V]
  {I : Type w} [MulAction G I] {Z : Type z}

variable {W : World G V I Z} {H L : Subgroup G} {x y : V} {i : I}

variable {K : Type u} [Group K] {q : K →* G} {a b c : K}

variable {F : Type*} [Group F]

variable {D : W.Labels q H F} {n m : ℕ} {u v : F}


theorem Route.loop (R : W.Arranged q H) (h : D.Route n x x u) : u = 1 := by
  induction n using Nat.strong_induction_on generalizing x u with
  | h n ih =>
    cases h with
    | nil => rfl
    | @step n x y _ d a hx hy h =>
      rcases h.split R a with he | ⟨l,r,s,t,p,f,hl,hp,heq,hs,ht,hf,hu⟩
      · have ey := W.region_unique q hy hx he
        subst y
        rw [D.refl _ _ hx,one_mul]
        exact ih n (by omega) h
      · have e := W.region_unique q hy hs heq
        subst s
        have hp' := ih l (by omega) hp
        rw [hu,hp',one_mul,← mul_assoc,D.comp a _ _ _ hx hy ht]
        exact ih (r+1) (by omega) (.step a hx ht hf)

theorem Route.unique (R : W.Arranged q H) (h : D.Route n x y u) (k : D.Route m x y v) :
    u = v := mul_inv_eq_one.mp ((h.trans k.reverse).loop R)

variable (D) (R : W.Arranged q H)

/-- The path product from the base. Its value outside the component is immaterial. -/
noncomputable def potential (y : V) : F := by
  classical
  exact if h : ∃ f, ∃ n, D.Route n W.base y f then h.choose else 1

include R in
theorem potential_eq (h : D.Route n W.base y u) : D.potential y = u := by
  classical
  have hex : ∃ f, ∃ n, D.Route n W.base y f := ⟨u,n,h⟩
  rw [potential,dif_pos hex]
  obtain ⟨m,hm⟩ := hex.choose_spec
  exact hm.unique R h

include R in
theorem potential_base : D.potential W.base = 1 := D.potential_eq R (.nil _)

include R in
theorem potential_route (hy : W.Fits q H y) : ∃ n, D.Route n W.base y (D.potential y) := by
  obtain ⟨n,f,hf⟩ := D.route_exists R (R.fits _ (W.base_core _)) hy
  rw [D.potential_eq R hf]
  exact ⟨n,hf⟩

include R in
theorem potential_trans (hx : W.Fits q H x) (h : D.Route n x y u) :
    D.potential y = D.potential x * u := by
  obtain ⟨m,hm⟩ := D.potential_route R hx
  exact D.potential_eq R (hm.trans h)

end Parafree.Almost.World.Labels
