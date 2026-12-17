module

public import Parafree.HmlSliceSeries
public import Parafree.HmlAdicTower
public import Parafree.HmlStarCosets
public import Parafree.HmlAdicCentralIso
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## Lemma 2.2 for any ambient division ring with the specified independence
-/

noncomputable section

namespace Parafree.Fractions.Slice

open scoped Classical

variable {G : Type} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}
  {P : System T M} {m : ℕ} (L : Window P m) {x y : M.D} {a : ℤ} {s : Bool}


/-- The arithmetic conditions on the normal subgroup, the cyclic character,
the coefficients and the finite series, including the possibility of redundant steps. -/
def Conclusion (q : ℕ) (D : Finset M.D) : Prop :=
  (T.H m).Normal ∧ (∃ d : ℕ, (T.H m).index = q^d) ∧ Function.Surjective L.W.char ∧
  (T.N m).Normal ∧ T.N m ≤ L.W.char.ker.map (T.H m).subtype ∧
  Series (⊤ : Subgroup (G ⧸ T.N m)) ⊥ ∧
  ∃ r : (G ⧸ T.H m) → G, Coordinates L r D

theorem conclusion [Group.FG G] {q : ℕ} (hi : ∃ d : ℕ, (T.H m).index = q^d)
    (r : (G ⧸ T.H m) → G) (hr : ∀ g, ∃ t, ∃ a ∈ T.H m, g = a*r t)
    (D : Finset M.D) (hD : ∀ x ∈ D, x ∈ hull M.act ⊤)
    (h : ∀ x ∈ D, x ∈ P.ring 0 m ∧ ∀ t, L.Ready (x * M.act (r t)⁻¹)) :
    Conclusion L q D :=
  ⟨inferInstance,hi,(stage_data L).1,inferInstance,(stage_data L).2.1,(stage_data L).2.2,
    r,formula4 L r hr D hD h⟩

theorem select [Group.FG G] [Nontrivial G] (P : System T M) (q : ℕ)
    (hi : ∀ n, ∃ d : ℕ, (T.H n).index = q^d)
    (D : Finset M.D) (hD : ∀ x ∈ D, x ∈ hull M.act ⊤) :
    ∃ (m : ℕ) (L : Window P m), Conclusion L q D := by
  obtain ⟨n,hn⟩ := P.simultaneous 0 (fun x : D => x.val) (fun x =>
    P.eventual 0 (by rw [T.start]; exact hD _ x.property))
  obtain ⟨g,hg⟩ := exists_ne (1 : G)
  obtain ⟨j,hj⟩ := T.sep _ hg
  let m := max n j
  obtain ⟨r,hr⟩ := System.right_reps (T.H m)
  let f (z : ↥D × (G ⧸ T.H m)) := z.1.val * M.act (r z.2)⁻¹
  let S := (Set.finite_range f).toFinset
  have hs : ∀ z ∈ S, z ∈ hull M.act ⊤ := by
    intro z hz
    obtain ⟨u,rfl⟩ := (Set.Finite.mem_toFinset _).mp hz
    exact mul_mem (hD _ u.1.property) (System.act_all _ _)
  have he : ∃ g, g ∉ T.N m := ⟨g,fun h => hj (T.antitone (le_max_right n j) h)⟩
  obtain ⟨W,hw⟩ := Window.exists_for P he S hs
  refine ⟨m,W,conclusion W (hi m) r hr D hD (fun x hx =>
    ⟨P.mono _ (le_max_left n j) (hn ⟨x,hx⟩),fun t => ?_⟩)⟩
  exact hw _ ((Set.Finite.mem_toFinset _).mpr ⟨(⟨x,hx⟩,t),rfl⟩)

theorem lemma22 [Group.FG G] [Nontrivial G] {q : ℕ} {α : Type}
    {e : G →* Adic.Limit.Free α q} (he : Function.Injective e) (hq : q.Prime)
    (hp : p.Prime) (h : ∀ H, Independent M.act H)
    (D : Finset M.D) (hD : ∀ x ∈ D, x ∈ hull M.act ⊤) :
    ∃ (T : Tower G) (P : System T M) (m : ℕ) (L : Window P m), Conclusion L q D := by
  obtain ⟨T,ht,_,_⟩ := Adic.Tower_data he hq
  let P : System T M := ⟨hp,fun _ => h _⟩
  exact ⟨T,P,select P q (fun i => (ht i).pindex hq) D hD⟩

end Parafree.Fractions.Slice

end

/-!
## Choosing the tree together with the two truncations
-/

noncomputable section

namespace Parafree.Fractions.Slice

open scoped Classical

variable {G : Type} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}
  {P : System T M} {m : ℕ} (L : Window P m) {x y : M.D} {a : ℤ} {s : Bool}


theorem combined [Group.FG G] [Nontrivial G] {α : Type} {e : G →* Pro.P α}
    (he : Function.Injective e) {q : ℕ} (hi : ∀ i, ∃ d : ℕ, (T.H i).index = q^d)
    (P : System T M) (A : Family M.act) (H : Subgroup G)
    (D : Finset M.D) (hD : ∀ x ∈ D, x ∈ hull M.act ⊤) :
    ∃ (m : ℕ) (L : Window P m), Conclusion L q D ∧ IsFreeGroup L.W.char.ker ∧
      Nonempty (Adic.Star.CosetTree (kernelInclusion L.W.char) (Pro.dClosure M.act H)) := by
  have : Countable G := countable_fg G
  obtain ⟨B⟩ := Pro.relative_family M.act H
  obtain ⟨m,L,R,hd⟩ := Pro.prepare_list P (B.join A) D hD
  exact ⟨m,L,conclusion L (hi m) R.r R.reps D hD hd,Pro.kernel_free he R,
    Adic.Star.cosetTree (Pro.relative_image R) (Pro.residual_sub
      (e := e.comp (kernelInclusion L.W.char)) (he.comp (kernelInclusion_injective _)))⟩

theorem lemma23_same [Group.FG G] [Nontrivial G] {α : Type} {e : G →* Pro.P α}
    (h : Pro.Compatible e M) (H : Subgroup G)
    (D : Finset M.D) (hD : ∀ x ∈ D, x ∈ hull M.act ⊤) :
    ∃ (T : Tower G) (P : System T M) (m : ℕ) (L : Window P m),
      Conclusion L p D ∧ IsFreeGroup L.W.char.ker ∧
      Nonempty (Adic.Star.CosetTree (kernelInclusion L.W.char) (Pro.dClosure M.act H)) := by
  obtain ⟨T,P,ht⟩ := h.system
  obtain ⟨A⟩ := h.family
  exact ⟨T,P,combined h.injective (fun i => (ht i).pindex h.prime) P A H D hD⟩

end Parafree.Fractions.Slice

end
