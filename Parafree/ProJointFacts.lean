module

public import Parafree.ProJointModel
import Lean.Elab.Tactic.Omega

/-!
# Coset independence and separating derivations survive arbitrary directed unions
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u

open Fractions Filter

variable {α G : Type u} [Group G] {p : ℕ}

variable (M : ∀ i : Finset G, Model (localGroup i) p) (L : ProductLimit M)
  {H : Subgroup G} {a : L.D}

theorem joint_hull (h : a ∈ hull (jointModel M L).act H) :
    ∃ x : ∀ i, (M i).D, L.out x = a ∧ ∀ᶠ i in towards G, x i ∈ hull (M i).act (H.subgroupOf (localGroup i)) := by
  unfold hull at h
  induction h using Subfield.closure_induction with
  | mem x hx =>
    obtain ⟨g,hg,rfl⟩ := hx
    exact ⟨entry M g,rfl,(member g).mono (fun i hi => by
      rw [entry_apply M hi]; exact in_hull hg)⟩
  | one => exact ⟨1,map_one _,Eventually.of_forall fun _ => one_mem _⟩
  | add _ _ _ _ ih ih' =>
    obtain ⟨x,rfl,hx⟩ := ih
    obtain ⟨y,rfl,hy⟩ := ih'
    exact ⟨x+y,map_add _ _ _,(hx.and hy).mono fun _ he => add_mem he.1 he.2⟩
  | neg _ _ ih =>
    obtain ⟨x,rfl,hx⟩ := ih
    exact ⟨-x,map_neg _ _,hx.mono fun _ he => neg_mem he⟩
  | inv _ _ ih =>
    obtain ⟨x,rfl,hx⟩ := ih
    exact ⟨_,L.inv x,hx.mono fun _ he => inv_mem he⟩
  | mul _ _ _ _ ih ih' =>
    obtain ⟨x,rfl,hx⟩ := ih
    obtain ⟨y,rfl,hy⟩ := ih'
    exact ⟨x*y,map_mul _ _ _,(hx.and hy).mono fun _ he => mul_mem he.1 he.2⟩

theorem joint_outside (h : Outside (jointModel M L).act H a) :
    ∃ x : ∀ i, (M i).D, L.out x = a ∧ ∀ᶠ i in towards G, Outside (M i).act (H.subgroupOf (localGroup i)) (x i) := by
  induction h with
  | zero => exact ⟨0,map_zero _,Eventually.of_forall fun _ => .zero⟩
  | @term a g ha hg =>
    obtain ⟨x,rfl,hx⟩ := joint_hull M L (H := H) ha
    refine ⟨x*entry M g,map_mul _ _ _,?_⟩
    filter_upwards [hx,member g] with i hi h
    rw [Pi.mul_apply,entry_apply M h]
    exact .term hi hg
  | add _ _ ih ih' =>
    obtain ⟨x,rfl,hx⟩ := ih
    obtain ⟨y,rfl,hy⟩ := ih'
    exact ⟨x+y,map_add _ _ _,(hx.and hy).mono fun _ he => .add he.1 he.2⟩

theorem joint_independent (hi : ∀ᶠ i in towards G, Independent (M i).act (H.subgroupOf (localGroup i))) :
    Independent (jointModel M L).act H := by
  intro a ha ho
  obtain ⟨x,rfl,hx⟩ := joint_hull M L ha
  obtain ⟨y,he,hy⟩ := joint_outside M L ho
  apply (L.eq_zero _).mpr
  filter_upwards [hi,hx,hy,(L.eq _ _).mp he] with i h h₁ h₂ h₃
  exact h _ h₁ (h₃ ▸ h₂)


theorem joint_detects {x y : G} (hn : ¬ Commute x y)
    (hi : ∀ i, ∀ g h : localGroup i, ¬ Commute g h → Detects (M i).act g h) :
    Detects (jointModel M L).act x y := by
  classical
  have hex (i : Finset G) : ∃ d : G → (M i).D,
      (∀ g h, g ∈ localGroup i → h ∈ localGroup i →
        d (g*h) = d g + entry M g i * d h) ∧
      (x ∈ localGroup i → y ∈ localGroup i →
        d y ≠ (entry M y i-1)*(entry M x i-1)⁻¹*d x) := by
    by_cases h : x ∈ localGroup i ∧ y ∈ localGroup i
    · let u : localGroup i := ⟨x,h.1⟩
      let v : localGroup i := ⟨y,h.2⟩
      obtain ⟨d,hd,he⟩ := hi i u v (fun e => hn (congrArg Subtype.val e))
      refine ⟨fun z => if h : z ∈ localGroup i then d ⟨z,h⟩ else 0,?_,?_⟩
      · intro g k hg hk
        dsimp only
        rw [dif_pos ((localGroup i).mul_mem hg hk),dif_pos hg,dif_pos hk,entry_apply M hg]
        exact hd ⟨_,hg⟩ ⟨_,hk⟩
      intro hx hy
      dsimp only
      rw [dif_pos hy,dif_pos hx,entry_apply M hx,entry_apply M hy]
      exact he
    exact ⟨fun _ => 0,by simp,fun hx hy => (h ⟨hx,hy⟩).elim⟩
  choose d hd he using hex
  refine ⟨fun g => L.out (fun i => d i g),?_,?_⟩
  · intro g k
    change L.out (fun i => d i (g*k)) = L.out (fun i => d i g) +
      L.out (entry M g) * L.out (fun i => d i k)
    rw [← map_mul,← map_add,L.eq]
    filter_upwards [member g,member k] with i hg hk
    exact hd i g k hg hk
  let a (g : G) := entry M g - 1
  have ha (g : G) : L.out (entry M g) - 1 = L.out (a g) := by
    rw [show a g = entry M g - 1 from rfl,map_sub,map_one]
  change L.out (fun i => d i y) ≠
    (L.out (entry M y) - 1) * (L.out (entry M x) - 1)⁻¹ * L.out (fun i => d i x)
  rw [ha,ha,← L.inv,← L.out.map_mul,← L.out.map_mul,ne_eq,L.eq]
  intro ht
  obtain ⟨i,hx,hy,hi⟩ := ((member x).and ((member y).and ht)).exists
  exact he i hx hy hi

end Parafree.Pro
