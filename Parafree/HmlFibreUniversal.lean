module

public import Parafree.HmlFibreRelative
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The normal graph of the prescribed lift of the common kernel
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Fibre

variable {B C D V : Type} [Group B] [Group C] [Group D] [Group V]
  {p : B →* D} {t : C →* D}

variable (f : pull p t →* V)

abbrev E := pull f (mult f)
abbrev forget := first f (mult f)
abbrev image := second f (mult f)

def graph : (p.ker × t.ker) →* E f :=
  ((inc p t).prod (part f)).codRestrict (E f) fun z => (mult_part f z).symm

theorem graph_inj : Function.Injective ((forget f).comp (graph f)) :=
  (common p t).ker.subtype_injective.comp (axes p t).injective

theorem graph_range : ((forget f).comp (graph f)).range = (common p t).ker := by
  ext g
  constructor
  · rintro ⟨z,rfl⟩
    exact (axes p t z).property
  intro hg
  exact ⟨(axes p t).symm ⟨g,hg⟩,congrArg Subtype.val
    ((axes p t).apply_symm_apply ⟨g,hg⟩)⟩

theorem central_kernel : (forget f).ker ≤ Subgroup.center (E f) := by
  intro z hz
  have he : mult f (image f z) = 1 :=
    ((mem_pull _).mp z.property).symm.trans ((congrArg f (MonoidHom.mem_ker.mp hz)).trans
      (map_one _))
  apply Subgroup.mem_center_iff.mpr
  intro x
  apply Subtype.ext
  apply Prod.ext
  · change forget f x * forget f z = forget f z * forget f x
    rw [MonoidHom.mem_ker.mp hz,mul_one,one_mul]
  exact Subgroup.mem_center_iff.mp (mult_central f he) (image f x)

theorem conjugate_left (u : E f) (z : p.ker × t.ker) :
    f (forget f u * axisL p t z.1 * (forget f u)⁻¹) =
      (image f u).1.val * (part f z).1.val * (image f u).1.val⁻¹ := by
  have hu : f (forget f u) = (image f u).1.val * (image f u).2.val := u.property
  have hz : f (axisL p t z.1) = (part f z).1.val := rfl
  rw [map_mul,map_mul,map_inv,hu,hz,mul_inv_rev,
    mul_assoc (image f u).1.val,(commute f (part f z).1 (image f u).2).symm.eq]
  group

theorem conjugate_right (u : E f) (z : p.ker × t.ker) :
    f (forget f u * axisR p t z.2 * (forget f u)⁻¹) =
      (image f u).2.val * (part f z).2.val * (image f u).2.val⁻¹ := by
  have hu : f (forget f u) = (image f u).2.val * (image f u).1.val :=
    (show f (forget f u) = (image f u).1.val * (image f u).2.val from u.property).trans
      (commute f _ _).eq
  have hz : f (axisR p t z.2) = (part f z).2.val := rfl
  rw [map_mul,map_mul,map_inv,hu,hz,mul_inv_rev,
    mul_assoc (image f u).2.val,(commute f (image f u).1 (part f z).2).eq]
  group

end Parafree.Pro.Homology.Revised.Fibre

end

/-!
## Splitting off the two projections over the binary icosahedral quotient
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Fibre

variable {B C D V : Type} [Group B] [Group C] [Group D] [Group V]
  {p : B →* D} {t : C →* D}

variable (f : pull p t →* V)

instance graph_normal : (graph f).range.Normal := by
  constructor
  rintro _ ⟨z,rfl⟩ u
  let g := forget f u
  let a := first p t g
  let b := second p t g
  let r : p.ker := ⟨a*z.1.val*a⁻¹,(inferInstance : p.ker.Normal).conj_mem _ z.1.property _⟩
  let s : t.ker := ⟨b*z.2.val*b⁻¹,(inferInstance : t.ker.Normal).conj_mem _ z.2.property _⟩
  have hl : axisL p t r = g * axisL p t z.1 * g⁻¹ := by
    refine Subtype.ext (Prod.ext rfl ?_)
    change (1 : C) = b * 1 * b⁻¹
    rw [mul_one,mul_inv_cancel]
  have hr : axisR p t s = g * axisR p t z.2 * g⁻¹ := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    change (1 : B) = a * 1 * a⁻¹
    rw [mul_one,mul_inv_cancel]
  refine ⟨(r,s),Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))⟩
  · apply Subtype.ext
    exact (congrArg f hl).trans (conjugate_left f u z)
  apply Subtype.ext
  exact (congrArg f hr).trans (conjugate_right f u z)

section
variable {p : B →* Ico.A} {t : C →* Ico.A} [Group.IsNilpotent V]
    (hp : Function.Surjective p) (ht : Function.Surjective t) (v : pull p t →* V)

include hp ht

theorem forget_onto : Function.Surjective (forget v) := by
  intro g
  obtain ⟨n,hn⟩ := captures (common_surj hp ht) v g
  obtain ⟨z,rfl⟩ := (axes p t).surjective n
  exact ⟨⟨(g,part v z),hn.symm.trans (mult_part v z).symm⟩,rfl⟩

theorem split :
    ∃ k : pull p t →* (left v × right v),
      (∀ g, mult v (k g) = v g) ∧ (∀ z, k (inc p t z) = part v z) := by
  obtain ⟨s,hs,hs'⟩ := relative Ico.lifts (common_surj hp ht) (forget_onto hp ht v)
    (central_kernel v) (graph_inj v) (graph_range v)
  refine ⟨(image v).comp s,?_,fun z => congrArg (image v) (hs' z)⟩
  intro g
  have hx : v (forget v (s g)) = mult v (image v (s g)) := (s g).property
  exact hx.symm.trans (congrArg v (hs g))

end

end Parafree.Pro.Homology.Revised.Fibre

end

/-!
## Nilpotent images of the fibre product extend uniquely to the direct product
-/

noncomputable section

namespace Parafree.Pro.Homology.Revised.Fibre

variable {B C V : Type} [Group B] [Group C] [Group V]
  {p : B →* Ico.A} {t : C →* Ico.A}
  (hp : Function.Surjective p) (ht : Function.Surjective t)

include hp ht

theorem extend [Group.IsNilpotent V] (v : pull p t →* V) :
    ∃ k : B × C →* V, ∀ g : pull p t, k g.val = v g := by
  obtain ⟨k,hk,hz⟩ := split hp ht v
  let l := (MonoidHom.fst _ _).comp k
  let r := (MonoidHom.snd _ _).comp k
  have hl : (first p t).ker ≤ l.ker := by
    intro g hg
    have hu : g.val.1 = 1 := hg
    have hv : t g.val.2 = 1 :=
      ((mem_pull _).mp g.property).symm.trans ((congrArg p hu).trans (map_one _))
    let y : t.ker := ⟨g.val.2,hv⟩
    have he : g = inc p t (1,y) := Subtype.ext (Prod.ext hu rfl)
    rw [MonoidHom.mem_ker,he]
    change (k (inc p t (1,y))).1 = _
    rw [hz]
    exact map_one (v.comp (axisL p t)).rangeRestrict
  have hr : (second p t).ker ≤ r.ker := by
    intro g hg
    have hu : g.val.2 = 1 := hg
    have hv : p g.val.1 = 1 :=
      ((mem_pull _).mp g.property).trans ((congrArg t hu).trans (map_one _))
    let x : p.ker := ⟨g.val.1,hv⟩
    have he : g = inc p t (x,1) := Subtype.ext (Prod.ext rfl hu)
    rw [MonoidHom.mem_ker,he]
    change (k (inc p t (x,1))).2 = _
    rw [hz]
    exact map_one (v.comp (axisR p t)).rangeRestrict
  obtain ⟨a,ha⟩ := descend (first_onto p ht) l hl
  obtain ⟨b,hb⟩ := descend (second_onto hp t) r hr
  refine ⟨(mult v).comp (a.prodMap b),fun g => ?_⟩
  change mult v (a (first p t g),b (second p t g)) = v g
  rw [ha,hb]
  exact hk _

theorem unique [Group.IsNilpotent V] (f g : B × C →* V)
    (h : ∀ a : pull p t, f a.val = g a.val) : f = g := by
  have hl : f.comp (MonoidHom.inl B C) = g.comp (MonoidHom.inl B C) :=
    nil_equal hp fun n => h (axisL p t n)
  have hr : f.comp (MonoidHom.inr B C) = g.comp (MonoidHom.inr B C) :=
    nil_equal ht fun n => h (axisR p t n)
  apply MonoidHom.ext
  rintro ⟨a,b⟩
  rw [show (a,b) = (a,1) * (1,b) by simp,map_mul,map_mul]
  exact congrArg₂ (· * ·) (DFunLike.congr_fun hl a) (DFunLike.congr_fun hr b)

theorem universal [Group.IsNilpotent V] (v : pull p t →* V) :
    ∃! k : B × C →* V, k.comp (pull p t).subtype = v := by
  obtain ⟨k,hk⟩ := extend hp ht v
  exact ⟨k,MonoidHom.ext hk,fun f hf => unique hp ht _ _ (fun g =>
    (DFunLike.congr_fun hf g).trans (hk _).symm)⟩

end Parafree.Pro.Homology.Revised.Fibre

end
