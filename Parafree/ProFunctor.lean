module

public import Parafree.ProLimit
import Lean.Elab.Tactic.Omega

/-!
# Functoriality, density at each level, and the compatible action on the completion
-/

@[expose] public section

noncomputable section

namespace Parafree.Pro

universe u v w

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {p : ℕ} {A : Type w} [Group A]

theorem lower_map (f : G →* Q) (n : ℕ) {x : G} (hx : x ∈ lowerCentral G n) :
    f x ∈ lowerCentral Q n := by
  have h : (lowerCentral G n).map f ≤ lowerCentral Q n := by
    rw [lowerCentral, Subgroup.map_lowerCentralSeries]
    exact Subgroup.lowerCentralSeries_mono n le_top
  exact h (Subgroup.mem_map.mpr ⟨_,hx,rfl⟩)

def onStage (f : G →* Q) (n : ℕ) : Stage G n →* Stage Q n :=
  QuotientGroup.lift (lowerCentral G n) ((quot Q n).comp f)
    (fun _ hx => (QuotientGroup.eq_one_iff _).mpr (lower_map f n hx))

@[simp] theorem onStage_quot (f : G →* Q) (n : ℕ) (g : G) :
    onStage f n (quot G n g) = quot Q n (f g) := rfl

theorem onStage_down (f : G →* Q) {i j : ℕ} (h : i ≤ j) (x : Stage G j) :
    down Q h (onStage f j x) = onStage f i (down G h x) := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (lowerCentral G j) x
  rfl

def induced (f : G →* Q) : Completion G →* Completion Q where
  toFun x := ⟨fun i => onStage f i (proj G i x),fun i j h => by
    rw [onStage_down,down_proj]⟩
  map_one' := Subtype.ext (funext fun n => (congrArg (onStage f n) (map_one (proj G n))).trans (map_one _))
  map_mul' x y := Subtype.ext (funext fun n => (congrArg (onStage f n) (map_mul (proj G n) x y)).trans (map_mul _ _ _))

@[simp] theorem proj_induced (f : G →* Q) (i : ℕ) (x : Completion G) :
    proj Q i (induced f x) = onStage f i (proj G i x) := rfl

@[simp] theorem induced_unit (f : G →* Q) (g : G) :
    induced f (unit G g) = unit Q (f g) := coord_ext (fun _ => rfl)

theorem induced_leftInverse {f : G →* Q} {g : Q →* G} (h : Function.LeftInverse g f) :
    Function.LeftInverse (induced g) (induced f) := by
  intro x
  apply coord_ext
  intro i
  obtain ⟨a,ha⟩ := approx x i
  rw [proj_induced,proj_induced,ha i le_rfl,onStage_quot,onStage_quot,h a]

theorem completion_equiv (e : G ≃* Q) : Nonempty (Completion G ≃* Completion Q) := by
  let f := induced e.toMonoidHom
  let g := induced e.symm.toMonoidHom
  have h : Function.LeftInverse g f := induced_leftInverse e.left_inv
  have k : Function.LeftInverse f g := induced_leftInverse e.right_inv
  exact ⟨MulEquiv.ofBijective f ⟨h.injective,k.surjective⟩⟩

theorem FiniteLevel.induced {f : Completion Q →* A} (h : FiniteLevel f)
    (g : G →* Q) : FiniteLevel (f.comp (Pro.induced g)) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨i,fun x hx => hi ?_⟩
  rw [MonoidHom.mem_ker,proj_induced,show proj G i x = 1 from hx,map_one]

theorem FiniteLevel.prod {f : Completion G →* Q} {g : Completion G →* A}
    (hf : FiniteLevel f) (hg : FiniteLevel g) : FiniteLevel (f.prod g) := by
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := hg
  exact ⟨max i j,fun _ h => Prod.ext
    (show f _ = 1 from hi (proj_antitone G (le_max_left _ _) h))
    (show g _ = 1 from hj (proj_antitone G (le_max_right _ _) h))⟩

theorem FiniteLevel.range {f : Completion G →* Q} (h : FiniteLevel f) (x : Completion G) :
    ∃ a : G, f (unit G a) = f x := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨a,ha⟩ := approx x i
  exact ⟨a,(FiniteLevel.factors hi _ (unit G a) (ha _ le_rfl)).symm⟩

end Parafree.Pro
