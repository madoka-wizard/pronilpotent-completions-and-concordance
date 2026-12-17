module

public import Parafree.TwinFinite
public import Mathlib.GroupTheory.Schreier
public import Parafree.CoxAtlas
import Lean.Elab.Tactic.Omega

/-!
# Refining finite tests on the base
-/

@[expose] public section

noncomputable section

namespace Parafree.Coherence.Twin

open Stage
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {F H K : Stage G} {s t : Bool} {a b c d g : T.P.B}


def base (F : Stage G) : T.P.B →* F.Q := F.π.comp T.P.i

theorem refine_base (h : F.Refines H) (he : T.base F a = T.base F b) :
    T.base H a = T.base H b := h he

theorem test_j (s : Bool) (a : T.P.B) : Eventually (fun F =>
    ∀ x ∈ T.J s, T.base F a = T.base F x → a ∈ T.J s) := by
  by_cases ha : a ∈ T.J s
  · exact Eventually.always fun _ _ _ _ => ha
  obtain ⟨Q,_,_,f,hf⟩ := T.separate_subgroup s ha
  let H : Stage G := { Q := Q, π := f }
  exact ⟨H,fun _ e _ hx he => False.elim (hf _ hx (e he))⟩

theorem test_one (a : T.P.B) : Eventually (fun F =>
    T.base F a = 1 → a = 1) := by
  refine ((T.test_j false a).both (T.test_j true a)).mono ?_
  rintro F ⟨h,k⟩ e
  have he : T.base F a = T.base F 1 := e.trans (map_one _).symm
  exact T.separated false a 1 (h _ (Subgroup.one_mem _) he)
    (by rw [one_mul,inv_one,mul_one];exact k _ (Subgroup.one_mem _) he)

theorem test_eq (a b : T.P.B) : Eventually (fun F =>
    T.base F a = T.base F b → a = b) := by
  refine (T.test_one (a⁻¹*b)).mono ?_
  intro F h he
  exact inv_mul_eq_one.mp (h (by rw [map_mul,map_inv,he,inv_mul_cancel]))

theorem test_double (t : Bool) (L : Subgroup T.P.B) (hf : L.FG) (b g : T.P.B) :
    Eventually (fun F => ∀ y ∈ T.double t L b, T.base F g = T.base F y →
      g ∈ T.double t L b) := by
  by_cases hg : g ∈ T.double t L b
  · exact Eventually.always fun _ _ _ _ => hg
  obtain ⟨Q,_,_,f,hf⟩ := T.separate_group t L hf b g hg
  let H : Stage G := { Q := Q, π := f }
  exact ⟨H,fun _ e _ hx he => False.elim (hf _ hx (e he))⟩

theorem j_fg (s : Bool) : Group.FG (T.J s) := by
  let _ := (Group.fg_iff_subgroup_fg _).mpr T.P.fgA
  exact Group.fg_range (T.j s)

def part (K : Stage G) (s : Bool) := (T.base K).ker ⊓ T.J s

theorem part_fg (K : Stage G) (s : Bool) : (T.part K s).FG := by
  let _ := T.j_fg s
  let W := (T.base K).ker.subgroupOf (T.J s)
  let _ : Group.FG W := inferInstance
  have he : W.map (T.J s).subtype = T.part K s := by
    ext x
    exact ⟨fun ⟨a,ha,e⟩ => e ▸ (show a.val ∈ T.part K s from ⟨ha,a.property⟩),
      fun hx => ⟨⟨x,hx.2⟩,hx.1,rfl⟩⟩
  rw [← he]
  have hw := Group.fg_range ((T.J s).subtype.comp W.subtype)
  rw [MonoidHom.range_comp,Subgroup.range_subtype] at hw
  exact (Group.fg_iff_subgroup_fg _).mp hw

end Parafree.Coherence.Twin

end

/-!
## Prescribing the coarse value of the first factor in a double coset
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Stage
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {F H K : Stage G} {s t : Bool} {a b c d g : T.P.B}


def Accurate (K F : Stage G) (s t : Bool) (b g : T.P.B) : Prop :=
  ∀ a ∈ T.J s, ∀ c ∈ T.J t, T.base F g = T.base F (a*b*c) →
    ∃ a' ∈ T.J s, ∃ c' ∈ T.J t, g = a'*b*c' ∧ T.base K a = T.base K a'

def samples (K : Stage G) (s : Bool) : Set K.Q := T.base K '' (T.J s : Set T.P.B)

theorem sample_mem (K : Stage G) (ha : a ∈ T.J s) :
    T.base K a ∈ T.samples K s := ⟨a,ha,rfl⟩

theorem accurate (K : Stage G) (s t : Bool) (b g : T.P.B) :
    Eventually (fun F => T.Accurate K F s t b g) := by
  choose v hv ev using (show ∀ z : T.samples K s, ∃ v ∈ T.J s, T.base K v = z.val
    from fun z => z.property)
  have he := Eventually.all (fun z =>
    T.test_double t (T.part K s) (T.part_fg K s) (v z * b) g)
  apply he.mono
  intro F h a ha c hc hh
  let z : T.samples K s := ⟨_,T.sample_mem K ha⟩
  have hv' : T.base K (v z) = T.base K a := ev z
  have hm : a * (v z)⁻¹ ∈ T.part K s :=
    ⟨by apply MonoidHom.mem_ker.mpr; rw [map_mul,map_inv,hv',mul_inv_cancel],
      (T.J s).mul_mem ha ((T.J s).inv_mem (hv z))⟩
  have hd : a*b*c ∈ T.double t (T.part K s) (v z*b) :=
    ⟨_,hm,c,hc,by rw [mul_assoc a,inv_mul_cancel_left]⟩
  obtain ⟨u,hu,d,hd,he⟩ := h z _ hd hh
  refine ⟨u*v z,(T.J s).mul_mem hu.2 (hv z),d,hd,?_,?_⟩
  · rw [mul_assoc u]
    exact he.symm
  rw [map_mul,MonoidHom.mem_ker.mp hu.1,one_mul,hv']

theorem both_sides (K : Stage G) (b g : T.P.B) :
    Eventually (fun F => ∀ s t, T.Accurate K F s t b g) :=
  Eventually.all fun s => Eventually.all fun t => T.accurate K s t b g

end Parafree.Coherence.Twin

end

/-!
## Accurate finite quotients on any prescribed finite set
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Stage
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {F H K : Stage G} {s t : Bool} {a b c d g : T.P.B}


structure Fine (K F : Stage G) (E : Set T.P.B) : Prop where
  refines : F.Refines K
  inj : Set.InjOn (T.base F) E
  single : ∀ a ∈ E, ∀ s, ∀ x ∈ T.J s, T.base F a = T.base F x → a ∈ T.J s
  accurate : ∀ b ∈ E, ∀ g ∈ E, ∀ s t, T.Accurate K F s t b g

theorem fine {E : Set T.P.B} (he : E.Finite) (K : Stage G) :
    Eventually (fun F => T.Fine K F E) := by
  have ha : Eventually (fun F => ∀ a ∈ E, ∀ b ∈ E, T.base F a = T.base F b → a = b) :=
    Eventually.all_set he (fun a _ => Eventually.all_set he fun b _ => T.test_eq a b)
  have hb : Eventually (fun F => ∀ a ∈ E, ∀ s, ∀ x ∈ T.J s,
      T.base F a = T.base F x → a ∈ T.J s) :=
    Eventually.all_set he fun a _ => Eventually.all fun s => T.test_j s a
  have hc : Eventually (fun F => ∀ b ∈ E, ∀ g ∈ E, ∀ s t, T.Accurate K F s t b g) :=
    Eventually.all_set he fun b _ => Eventually.all_set he fun g _ => T.both_sides K b g
  exact ((Eventually.after K).both (ha.both (hb.both hc))).mono fun _ h =>
    ⟨h.1,fun _ e _ f => h.2.1 _ e _ f,h.2.2.1,h.2.2.2⟩

variable {T} {E V : Set T.P.B}

theorem Fine.mono (h : T.Fine K F E) (hv : V ⊆ E) : T.Fine K F V :=
  ⟨h.refines,h.inj.mono hv,fun _ h' => h.single _ (hv h'),
    fun _ e _ f => h.accurate _ (hv e) _ (hv f)⟩

theorem Fine.lift (h : T.Fine K F E) (hb : b ∈ E) (hg : g ∈ E)
    (ha : a ∈ T.J s) (hc : c ∈ T.J t) (he : T.base F g = T.base F (a*b*c)) :
    ∃ a' ∈ T.J s, ∃ c' ∈ T.J t, g = a'*b*c' ∧ T.base K a = T.base K a' :=
  h.accurate b hb g hg s t a ha c hc he

end Parafree.Coherence.Twin

end

/-!
## Stable steps and the positive coordinate of each unoriented edge
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Stage
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {F H K : Stage G} {s t : Bool} {a b c d g : T.P.B}

variable {x y z : F.Q}


def up (F : Stage G) (s : Bool) := F.π (T.step s)
def offset (F : Stage G) (s : Bool) : F.Q := if s then 1 else T.up F false

def home (F : Stage G) (s : Bool) : Subgroup F.Q := (T.J s).map (T.base F)

def same (F : Stage G) (x y : F.Q) : Prop := ∃ b, x * T.base F b = y
def coset (F : Stage G) (s : Bool) (x y : F.Q) : Prop := x⁻¹*y ∈ T.home F s

structure Clear (F : Stage G) : Prop where
  height : ∀ s b, T.up F s ≠ T.base F b
  overlap : ∀ b c s t, T.base F b * T.up F t = T.up F s * T.base F c →
    s = t ∧ T.base F b ∈ T.home F s

theorem up_rev (F : Stage G) (s : Bool) : T.up F (!s) = (T.up F s)⁻¹ := by
  rw [up,T.step_rev,map_inv]; rfl

theorem offset_up (F : Stage G) (s : Bool) :
    T.up F s * T.offset F (!s) = T.offset F s := by
  cases s
  · exact mul_one _
  change T.up F true * T.up F (!true) = 1
  rw [T.up_rev,mul_inv_cancel]

theorem up_rel (F : Stage G) (s : Bool) (a : T.P.A) :
    T.base F (T.j s a) * T.up F s = T.up F s * T.base F (T.j (!s) a) := by
  simpa only [map_mul,up,base,MonoidHom.comp_apply] using congrArg F.π (T.step_rel s a)

theorem offset_rel (F : Stage G) (s : Bool) (a : T.P.A) :
    T.base F (T.j s a) * T.offset F s = T.offset F s * T.base F (T.j true a) := by
  cases s
  · exact T.up_rel F false a
  change _ * 1 = 1 * _
  rw [mul_one,one_mul]

theorem home_iff : x ∈ T.home F s ↔ ∃ a : T.P.A, T.base F (T.j s a) = x := by
  constructor
  · rintro ⟨b,⟨a,rfl⟩,rfl⟩
    exact ⟨a,rfl⟩
  rintro ⟨a,rfl⟩
  exact ⟨_,⟨a,rfl⟩,rfl⟩

theorem home_offset (F : Stage G) (s : Bool) (x : F.Q) :
    (T.offset F s)⁻¹*x*T.offset F s ∈ T.home F true ↔ x ∈ T.home F s := by
  rw [T.home_iff,T.home_iff]
  constructor
  · rintro ⟨a,h⟩
    refine ⟨a,mul_right_cancel (b := T.offset F s) ?_⟩
    rw [T.offset_rel,h,← mul_assoc (T.offset F s),mul_inv_cancel_left]
  rintro ⟨a,rfl⟩
  exact ⟨a,by rw [mul_assoc,T.offset_rel,inv_mul_cancel_left]⟩

end Parafree.Coherence.Twin

end

/-!
## Finite vertices and edge classes
-/

noncomputable section

namespace Parafree.Coherence.Twin

open Stage
open scoped Classical

universe u

variable {G : Type u} [Group G] (T : Twin G)

variable {F H K : Stage G} {s t : Bool} {a b c d g : T.P.B}

variable {x y z : F.Q}


abbrev Ports (F : Stage G) := F.Q ⧸ T.home F true

def port (F : Stage G) (x : F.Q) (s : Bool) : T.Ports F :=
  QuotientGroup.mk (x * T.offset F s)

theorem port_rev (F : Stage G) (x : F.Q) (s : Bool) :
    T.port F (x*T.up F s) (!s) = T.port F x s := by
  rw [port,mul_assoc,T.offset_up];rfl

theorem port_same : T.port F x s = T.port F y s ↔ T.coset F s x y := by
  rw [port,port,QuotientGroup.eq,mul_inv_rev,← mul_assoc, mul_assoc (T.offset F s)⁻¹,
    T.home_offset]; rfl

theorem coset_iff : T.coset F s x y ↔ ∃ a : T.P.A, x*T.base F (T.j s a) = y := by
  rw [coset,T.home_iff]
  exact ⟨fun ⟨a,e⟩ => ⟨a,by rw [e,mul_inv_cancel_left]⟩,
    fun ⟨a,e⟩ => ⟨a,by rw [← e,inv_mul_cancel_left]⟩⟩

theorem port_j (F : Stage G) (x : F.Q) (s : Bool) (a : T.P.A) :
    T.port F x s = T.port F (x*T.base F (T.j s a)) s :=
  T.port_same.mpr (T.coset_iff.mpr ⟨a,rfl⟩)

theorem mem_home (ha : a ∈ T.J s) :
    T.base F a ∈ T.home F s := ⟨a,ha,rfl⟩

theorem same_self (F : Stage G) (x : F.Q) : T.same F x x := ⟨1,by rw [map_one,mul_one]⟩

theorem same_of_coset (h : T.coset F s x y) : T.same F x y := by
  obtain ⟨a,ha⟩ := T.coset_iff.mp h
  exact ⟨_,ha⟩

variable {T}

theorem same.sym (h : T.same F x y) : T.same F y x := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨a⁻¹,by rw [map_inv,mul_inv_cancel_right]⟩

theorem same.trans (h : T.same F x y) (k : T.same F y z) : T.same F x z := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  exact ⟨a*b,by rw [map_mul,mul_assoc]⟩

theorem same.move (h : T.same F x y) (t : F.Q) : T.same F (t*x) (t*y) := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨a,mul_assoc _ _ _⟩

theorem same.base (x : F.Q) (a : T.P.B) : T.same F x (x*T.base F a) := ⟨a,rfl⟩

end Parafree.Coherence.Twin

end
