module

public import Parafree.PreparedFamily
public import Parafree.OpenCoordinates
import Lean.Elab.Tactic.Omega

/-!
# The two integral degrees and their coefficient fields
-/

@[expose] public section

noncomputable section

namespace Parafree.Fractions

universe u

variable {G : Type u} [Group G] {p : ℕ} {T : Tower G} {M : Model G p}
  {P : System T M} {m : ℕ} {L : Window P m} {A : Family M.act} {x y : M.D}

theorem hull_comp {B D : Type*} [Group B] [DivisionRing D]
    (σ : G →* D) (f : B →* G) (U : Subgroup B) :
    hull (σ.comp f) U = hull σ (U.map f) := by
  apply congrArg Subfield.closure
  ext a
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact ⟨f b,Subgroup.mem_map.mpr ⟨_,hb,rfl⟩,rfl⟩
  rintro ⟨g,hg,rfl⟩
  obtain ⟨b,hb,rfl⟩ := Subgroup.mem_map.mp hg
  exact ⟨_,hb,rfl⟩

def orient (s : Bool) (n : ℤ) := if s then -n else n

@[simp] theorem orient_invol (s : Bool) (n : ℤ) : orient s (orient s n) = n := by
  cases s <;> simp [orient]

theorem orient_inj (s : Bool) : Function.Injective (orient s) :=
  Function.LeftInverse.injective (g := orient s) (orient_invol s)

theorem orient_sub (s : Bool) (a b : ℤ) :
    orient s (a-b) = orient s a - orient s b := by cases s <;> simp [orient] <;> omega

namespace Window

variable (L : Window P m)

abbrev restricted (_L : Window P m) := M.act.comp (T.H m).subtype

theorem ker_eq (a : T.H m) : a ∈ L.W.char.ker ↔ L.W.val a.val = 0 := by
  rw [MonoidHom.mem_ker,← Multiplicative.toAdd.injective.eq_iff]
  rfl

theorem ker_map : L.W.char.ker.map (T.H m).subtype = L.W.kernel := by
  ext g
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨a.property,(L.ker_eq a).mp ha⟩
  exact fun h => ⟨⟨g,h.1⟩,(L.ker_eq _).mpr h.2,rfl⟩

theorem kernel_field : hull L.restricted L.W.char.ker = hull M.act L.W.kernel := by
  rw [restricted,hull_comp,L.ker_map]

theorem full_field : hull L.restricted ⊤ = hull M.act (T.H m) := by
  rw [restricted,hull_comp,← MonoidHom.range_eq_map,Subgroup.range_subtype]

theorem kernel_growth : VirtAb ((T.H m) ⧸ L.W.char.ker) := by
  refine ⟨⊤,inferInstance,fun a _ b _ => ?_⟩
  apply (QuotientGroup.quotientKerEquivOfSurjective L.W.char (L.W.surjective L.onto)).injective
  rw [map_mul,map_mul,mul_comm]

def axis (s : Bool) : Axis L.restricted L.W.char.ker ⊤ ℤ where
  le := le_top
  deg g := (L.w s).val g.val
  prod a _ b _ := (L.w s).mul _ a.property _ b.property
  ker a _ := by
    rw [L.ker_eq]
    cases s <;> simp [w,Weight.signed]
  independent := by
    apply Independent.pullback (T.H m).subtype
    · rw [Subgroup.ker_subtype];exact bot_le
    rw [L.ker_map]
    exact P.ind L.W.le_kernel
  growth := L.kernel_growth

def t : G := L.onto.choose

theorem t_mem : L.t ∈ T.H m := L.onto.choose_spec.1

theorem t_val : L.W.val L.t = 1 := L.onto.choose_spec.2

def power (n : ℤ) : T.H m := ⟨L.t^n,(T.H m).zpow_mem L.t_mem n⟩

theorem value_power (n : ℤ) : L.W.val (L.t^n) = n := by
  rw [L.W.zpow L.t_mem,L.t_val,mul_one]

theorem power_degree (s : Bool) (n : ℤ) :
    (L.axis s).deg (L.power n) = orient s n := by
  change orient s (L.W.val (L.t^n)) = _
  rw [value_power]

include L in
theorem independent : Independent M.act (T.H m) := P.ind (T.le _)

end Window

end Parafree.Fractions
