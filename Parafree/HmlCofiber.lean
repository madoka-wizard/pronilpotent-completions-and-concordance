module

public import Parafree.HmlSimplicialGroups
public import Parafree.HmlContractible
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The additional last vertex of a bar path with a specified terminal value
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace BarSpace

abbrev none (G : Type) : Empty → G := Empty.elim
abbrev BG (G : Type) [Group G] := Loop (none G)

variable {G : Type} [Group G] {n : ℕ}

abbrev cell (n : ℕ) (v : ℕ → G) := path (none G) n v

def appendAt (n : ℕ) (v : ℕ → G) (g : G) (i : ℕ) := if i ≤ n then v i else g

omit [Group G] in
@[simp] theorem append_zero (n : ℕ) (v : ℕ → G) (g : G) :
    appendAt n v g 0 = v 0 := if_pos (Nat.zero_le _)

theorem append_root (n : ℕ) (v : ℕ → G) (g : G) :
    root (appendAt n v g) = appendAt n (root v) ((v 0)⁻¹*g) := by
  funext i
  simp only [root,appendAt,if_pos (Nat.zero_le n)]
  split <;> rfl

omit [Group G] in
theorem append_skip (v : ℕ → G) (g : G) {i : ℕ} (hi : i ≤ n+1) :
    appendAt (n+1) v g ∘ skip i = appendAt n (v ∘ skip i) g := by
  funext j
  simp only [Function.comp_apply,appendAt,skip]
  split_ifs <;> first | rfl | omega

def addLast (n : ℕ) (v : ℕ → G) (g : G) : BG G (n+1) := cell (n+1) (appendAt n v g)

theorem last (v : ℕ → G) (g : G) :
    d (n+1) (addLast n v g) = cell n v := by
  rw [addLast,cell,d_pos_path]
  apply path_eq
  intro i hi
  simp only [Function.comp_apply,appendAt,skip,if_pos (Nat.lt_succ_of_le hi),if_pos hi]

theorem other (v : ℕ → G) (g : G) {i : ℕ} (hi : i ≤ n+1) :
    d i (addLast (n+1) v g) =
      addLast n (v ∘ skip i) g * (addLast n (root v ∘ skip i) ((v 0)⁻¹*g))⁻¹ := by
  rw [addLast,cell,d,res_path _ (skip_valid _ _),append_root,append_skip _ _ hi,
    append_skip _ _ hi]
  rfl

abbrev Frame (G : Type) [Group G] (n : ℕ) := G × BG G (n+1)

def move (n : ℕ) (v : ℕ → G) : Equiv.Perm (Frame G n) where
  toFun x := (v 0 * x.1,addLast n v (v 0 * x.1) * x.2)
  invFun x := ((v 0)⁻¹ * x.1,(addLast n v x.1)⁻¹ * x.2)
  left_inv x := by simp
  right_inv x := by simp

def act (n : ℕ) : BG G n →* Equiv.Perm (Frame G n) :=
  FreeGroup.lift fun
    | .bar v => move n v.val
    | .disk a _ => Empty.elim a

theorem act_cell (v : ℕ → G) : act n (cell n v) = move n v := by
  rw [cell,path]
  split
  next h =>
    rw [map_one]
    apply Equiv.ext
    intro x
    change x = (v 0 * x.1,addLast n v (v 0 * x.1) * x.2)
    rw [h,one_mul,addLast,cell,path_triv _ (by rw [append_zero,h]),one_mul]
  next h =>
    rw [act,FreeGroup.lift_apply_of]
    change move n (clip n v) = move n v
    have hu (g : G) : addLast n (clip n v) g = addLast n v g := by
      apply path_eq
      intro i _
      unfold appendAt
      split
      · exact clip_at v (by assumption)
      rfl
    apply Equiv.ext
    intro x
    change (clip n v 0 * x.1,addLast n (clip n v) (clip n v 0 * x.1) * x.2) =
      (v 0 * x.1,addLast n v (v 0 * x.1) * x.2)
    rw [clip_zero,hu]

theorem act_apply (v : ℕ → G) (u : Frame G n) :
    act n (cell n v) u = (v 0 * u.1,addLast n v (v 0 * u.1) * u.2) :=
  congrArg (fun e => e u) (act_cell v)

theorem act_inverse (v : ℕ → G) (u : Frame G n) :
    act n (cell n v)⁻¹ u = ((v 0)⁻¹ * u.1,(addLast n v u.1)⁻¹ * u.2) := by
  rw [map_inv,act_cell]
  rfl

theorem last_act (x : BG G n) (u : Frame G n) :
    d (n+1) (act n x u).2 = x * d (n+1) u.2 := by
  induction x using Kan.induction (none G) generalizing u with
  | one => rw [map_one,one_mul]; rfl
  | mul x y hx hy =>
    rw [map_mul,Equiv.Perm.mul_apply,hx,hy,mul_assoc]
  | inv x hx =>
    have he := hx (act n x⁻¹ u)
    rw [← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one,Equiv.Perm.one_apply] at he
    rw [he,inv_mul_cancel_left]
  | bar v =>
    change d (n+1) (act n (cell n v) u).2 = _
    rw [act_apply,map_mul,last]
  | disk a => exact Empty.elim a

theorem other_act (x : BG G (n+1)) (u : Frame G (n+1)) {i : ℕ} (hi : i ≤ n+1) :
    ( (act (n+1) x u).1, d i (act (n+1) x u).2) = act n (d i x) (u.1,d i u.2) := by
  induction x using Kan.induction (none G) generalizing u with
  | one => rw [map_one,map_one,map_one]; rfl
  | mul x y hx hy =>
    rw [map_mul,Equiv.Perm.mul_apply,map_mul,map_mul,Equiv.Perm.mul_apply,hx,hy]
  | inv x hx =>
    have he := hx (act (n+1) x⁻¹ u)
    rw [← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel,map_one,Equiv.Perm.one_apply] at he
    rw [map_inv (d (X := BG G) (n := n) i),map_inv (act n),he,← Equiv.Perm.mul_apply,inv_mul_cancel,Equiv.Perm.one_apply]
  | bar v =>
    rw [show path (none G) (n+1) v = cell _ v from rfl,act_apply,
      map_mul (d i),other _ _ hi]
    have hd : d i (cell (n+1) v) =
        cell n (v ∘ skip i) * (cell n (root v ∘ skip i))⁻¹ := res_path _ (skip_valid _ _) _
    rw [hd,map_mul,Equiv.Perm.mul_apply,act_inverse,act_apply]
    simp only [Function.comp_apply,root,mul_inv_rev,inv_inv,mul_assoc,
      mul_inv_cancel_left,inv_mul_cancel_left]
  | disk a => exact Empty.elim a

end BarSpace

end Parafree.Pro.Homology.Kan

end

/-!
## Eilenberg–Mac Lane models for the free group and the target group
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

/-- The classifying-space property in the loop convention. -/
def Classifies (G : Type) [Group G] (X : ℕ → Type) [∀ i, Group (X i)] [Simplicial X] : Prop :=
  Nonempty (G ≃* Pi X 0) ∧ ∀ n : ℕ, Subsingleton (Pi X (n+1))

namespace BarSpace

variable {G : Type} [Group G] {n : ℕ}

def degree (n : ℕ) : BG G n →* G :=
  FreeGroup.lift fun
    | .bar v => v.val 0
    | .disk a _ => Empty.elim a

theorem degree_cell (v : ℕ → G) : degree n (cell n v) = v 0 := by
  by_cases hv : v 0 = 1
  · rw [cell,path_triv _ hv,map_one,hv]
  rw [cell,path,dif_neg hv,degree,FreeGroup.lift_apply_of]
  exact clip_zero n v

theorem degree_face (x : BG G (n+1)) (i : ℕ) :
    degree n (d i x) = degree (n+1) x := by
  induction x using Kan.induction (none G) with
  | one => simp
  | mul x y hx hy => rw [map_mul,map_mul,hx,hy,map_mul]
  | inv x hx => rw [map_inv,map_inv,hx,map_inv]
  | bar v =>
    have he : d i (cell (n+1) v) =
        cell n (v ∘ skip i) * (cell n (root v ∘ skip i))⁻¹ := res_path _ (skip_valid _ _) _
    change degree n (d i (cell (n+1) v)) = degree (n+1) (cell (n+1) v)
    rw [he,map_mul,map_inv,degree_cell,degree_cell,degree_cell]
    simp [root]
  | disk a => exact Empty.elim a

def read : ModB (BG G) 0 →* G :=
  QuotientGroup.lift _ (degree 0) (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_B.mp hx
    rw [MonoidHom.mem_ker,degree_face,← degree_face y 1,hy 0 le_rfl,map_one])

theorem read_point (x : G) : read (toPi (none G) x) = x :=
  degree_cell (n := 0) (fun _ => x)

def fundamental (G : Type) [Group G] : G ≃* Pi (BG G) 0 :=
  MulEquiv.ofBijective
    ({ toFun := fun x => cls ⟨point (none G) 0 x,Subgroup.mem_top _⟩
       map_one' := Subtype.ext (map_one (toPi (none G)))
       map_mul' := fun x y => Subtype.ext (map_mul (toPi (none G)) x y) } : G →* Pi (BG G) 0)
    ⟨fun _ _ h => (Function.LeftInverse.injective read_point) (congrArg Subtype.val h),
     fun y => by
       obtain ⟨x,hx⟩ := toPi_surjective (none G) y.val
       exact ⟨x,Subtype.ext hx⟩⟩

theorem bounds (x : Z (BG G) (n+1)) : q x.val = 1 := by
  let y := (act (n+1) x.val (1,1)).2
  have he : d (n+2) y = x.val := by
    rw [show y = (act (n+1) x.val (1,1)).2 from rfl,last_act]
    simp
  rw [← he]
  apply single_face le_rfl
  intro i hi hn
  have h := other_act x.val (1,1) (show i ≤ n+1 by omega)
  rw [mem_Z.mp x.property _ (by omega),map_one,Equiv.Perm.one_apply] at h
  exact (congrArg Prod.snd h).trans (map_one _)

theorem classifies (G : Type) [Group G] : Classifies G (BG G) := by
  refine ⟨⟨fundamental G⟩,fun i => ?_⟩
  have h (x : Pi (BG G) (i+1)) : x = 1 := by
    obtain ⟨y,rfl⟩ := cls_surj x
    exact Subtype.ext (bounds y)
  exact ⟨fun x y => (h x).trans (h y).symm⟩

end BarSpace

/-- Constant simplicial group, a model for the loop group of a wedge
of circles when G is free. -/
def Const (G : Type) (_ : ℕ) := G

instance constGroup (G : Type) [Group G] (n : ℕ) : Group (Const G n) := inferInstanceAs (Group G)

instance constSimplicial (G : Type) [Group G] : Simplicial (Const G) where
  pull _ _ _ := MonoidHom.id G
  congr _ _ _ := rfl
  ident _ := rfl
  trans _ _ := rfl

theorem classifies_const (G : Type) [Group G] : Classifies G (Const G) := by
  have h₀ : Function.Injective (cls (X := Const G) (n := 0)) := by
    intro x y he
    have hc : cls (x*y⁻¹) = 1 := by rw [map_mul,map_inv,he,mul_inv_cancel]
    obtain ⟨t,ht,ht'⟩ := mem_B.mp (cls_one.mp hc)
    exact mul_inv_eq_one.mp (Subtype.ext (ht'.symm.trans (ht 0 le_rfl)))
  let e : G ≃* Z (Const G) 0 := Subgroup.topEquiv.symm
  refine ⟨⟨e.trans (MulEquiv.ofBijective cls ⟨h₀,cls_surj⟩)⟩,fun i => ?_⟩
  have h (x : Pi (Const G) (i+1)) : x = 1 := by
    obtain ⟨y,rfl⟩ := cls_surj x
    have hy : y = 1 := Subtype.ext (mem_Z.mp y.property 0 (Nat.zero_le _))
    rw [hy,map_one]
  exact ⟨fun x y => (h x).trans (h y).symm⟩

end Parafree.Pro.Homology.Kan

end

/-!
## The based mapping cone, its meridian map and its universal nullhomotopy
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open BarSpace

namespace Cofiber

variable {α G : Type} [Group G] {μ : α → G}
    {X : ℕ → Type} [∀ i, Group (X i)] [Simplicial X] {m n : ℕ}

def meridian (μ : α → G) : Morph (Const (FreeGroup α)) (BG G) where
  map n := FreeGroup.lift fun a => point (none G) n (μ a)
  natural {m n} {f} hf x := by
    have he : FreeGroup.lift (fun a => point (none G) m (μ a)) =
        (res m f).comp (FreeGroup.lift fun a => point (none G) n (μ a)) := by
      apply FreeGroup.ext_hom
      intro a
      rw [MonoidHom.comp_apply,FreeGroup.lift_apply_of,FreeGroup.lift_apply_of]
      change _ = restrict _ _ _ _ _
      rw [restrict_clip _ hf,restrict_point _ hf]
    exact DFunLike.congr_fun he x

theorem on_edge (μ : α → G) (a : α) : (meridian μ).map n (FreeGroup.of a) =
    point (none G) n (μ a) := FreeGroup.lift_apply_of

theorem meridian_fundamental (μ : α → G) (x : FreeGroup α) :
    (meridian μ).pi 0 (cls (X := Const (FreeGroup α)) (n := 0) ⟨x,Subgroup.mem_top _⟩) =
      fundamental G (FreeGroup.lift μ x) := by
  let e : FreeGroup α ≃* Z (Const (FreeGroup α)) 0 := Subgroup.topEquiv.symm
  have he : ((meridian μ).pi 0).comp (cls.comp e.toMonoidHom) =
      (fundamental G).toMonoidHom.comp (FreeGroup.lift μ) := by
    apply FreeGroup.ext_hom
    intro a
    rw [MonoidHom.comp_apply,MonoidHom.comp_apply,MonoidHom.comp_apply,FreeGroup.lift_apply_of]
    apply Subtype.ext
    exact congrArg q (on_edge (n := 0) μ a)
  exact DFunLike.congr_fun he x

def embed (μ : α → G) : Morph (BG G) (Loop μ) :=
  (Marked.Hom.mk (μ := none G) (ν := μ) (MonoidHom.id _) Empty.elim
    (fun a => Empty.elim a)).morph

theorem embed_path (μ : α → G) (v : ℕ → G) : (embed μ).map n (BarSpace.cell n v) = path μ n v :=
  Marked.Hom.map_path _ _

/-- A based nullhomotopy on a constant simplicial group.
Evaluating on the identity simplex of Δ[1] gives one group homomorphism
with specified endpoints. Restriction defines all other components. -/
structure Data (μ : α → G) (X : ℕ → Type) [∀ i, Group (X i)] [Simplicial X] where
  base : Morph (BG G) X
  edge : FreeGroup α →* X 1
  left (x : FreeGroup α) : d 0 (edge x) = base.map 0 ((meridian μ).map 0 x)
  right (x : FreeGroup α) : d 1 (edge x) = 1

namespace Data

@[ext] theorem ext {a b : Data μ X} (h : a.base = b.base) (k : a.edge = b.edge) : a = b := by
  cases a
  cases b
  congr

variable (v : Data μ X)

def homotopy (f : ℕ → ℕ) (n : ℕ) := (res n f).comp v.edge

theorem homotopy_natural {t f : ℕ → ℕ} (ht : Valid n 1 t) (hf : Valid m n f)
    (x : FreeGroup α) : res m f (v.homotopy t n x) = v.homotopy (t ∘ f) m x :=
  res_comp ht hf _

theorem start {t : ℕ → ℕ} (ht : Valid n 1 t) (h : t 0 = 1) (a : α) :
    res n t (v.edge (FreeGroup.of a)) = v.base.map n (point (none G) n (μ a)) := by
  let g : ℕ → ℕ := fun _ => 0
  have hg : Valid n 0 g := ⟨monotone_const,le_rfl⟩
  have he : res n g (point (none G) 0 (μ a)) = point (none G) n (μ a) := by
    change restrict _ _ _ _ _ = _
    rw [restrict_clip _ hg,restrict_point _ hg]
  rw [← he,v.base.natural hg,← on_edge,← v.left,d,res_comp (skip_valid _ _) hg]
  apply res_eq
  intro i hi
  have := ht.le hi
  have := ht.1 (Nat.zero_le i)
  change t i = 1
  omega

theorem stop {t : ℕ → ℕ} (ht : Valid n 1 t) (h : t n = 0) (a : α) :
    res n t (v.edge (FreeGroup.of a)) = 1 := by
  let g : ℕ → ℕ := fun _ => 0
  have hg : Valid n 0 g := ⟨monotone_const,le_rfl⟩
  have he : res n g (d 1 (v.edge (FreeGroup.of a))) = 1 := by rw [v.right,map_one]
  rw [d,res_comp (skip_valid _ _) hg] at he
  refine Eq.trans (res_eq ?_ _) he
  intro i hi
  change t i = 0
  have := ht.1 hi
  omega

end Data

def disks (μ : α → G) : FreeGroup α →* Loop μ 1 :=
  FreeGroup.lift fun a => slit μ 1 a 1

theorem disks_of (μ : α → G) (a : α) :
    disks μ (FreeGroup.of a) = slit μ 1 a 1 := FreeGroup.lift_apply_of

def cocone (μ : α → G) : Data μ (Loop μ) where
  base := embed μ
  edge := disks μ
  left := by
    have he : (d 0).comp (disks μ) =
        ((embed μ).map 0).comp ((meridian μ).map 0) := by
      apply FreeGroup.ext_hom
      intro a
      change d 0 (disks μ (FreeGroup.of a)) = (embed μ).map 0 ((meridian μ).map 0 (FreeGroup.of a))
      rw [disks_of,on_edge,d_slit,
        if_pos le_rfl,slit_zero]
      exact (embed_path μ (fun _ => μ a)).symm
    exact DFunLike.congr_fun he
  right := by
    have he : (d 1).comp (disks μ) = 1 := by
      apply FreeGroup.ext_hom
      intro a
      rw [MonoidHom.comp_apply,disks_of,d_slit,if_neg (by decide : ¬ 1 ≤ 0),
        slit_large μ _ (by decide : 0 < 1)]
      rfl
    exact DFunLike.congr_fun he

end Cofiber

end Parafree.Pro.Homology.Kan

end

/-!
## The mapping cone universal property for every simplicial group
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

open BarSpace

namespace Cofiber

variable {α G : Type} [Group G] {μ : α → G}
    {X : ℕ → Type} [∀ i, Group (X i)] [Simplicial X] {m n : ℕ}

def restrictData (f : Morph (Loop μ) X) : Data μ X where
  base := f.comp (embed μ)
  edge := (f.map 1).comp (disks μ)
  left x := by rw [MonoidHom.comp_apply,← f.face,show d 0 (disks μ x) =
      (embed μ).map 0 ((meridian μ).map 0 x) from (cocone μ).left x]; rfl
  right x := by rw [MonoidHom.comp_apply,← f.face,
    show d 1 (disks μ x) = 1 from (cocone μ).right x,map_one]

theorem from_disk (μ : α → G) (a : α) {t : ℕ → ℕ} (ht : Valid n 1 t) :
    res n t (disks μ (FreeGroup.of a)) = disk μ n a t := by
  rw [disks_of,slit,res_disk μ ht a (step_valid _ _)]
  apply disk_eq μ a ((step_valid _ _).comp ht) ht
  intro i hi
  simp only [Function.comp_apply,step]
  have := ht.le hi
  split <;> omega

namespace Data

variable (b : Data μ X)

def extend (n : ℕ) : Loop μ n →* X n :=
  FreeGroup.lift fun
    | .bar v => b.base.map n (BarSpace.cell n v.val)
    | .disk a t => res n t.val (b.edge (FreeGroup.of a))

theorem extend_path (v : ℕ → G) :
    b.extend n (path μ n v) = b.base.map n (BarSpace.cell n v) := by
  by_cases hv : v 0 = 1
  · rw [path_triv μ hv,BarSpace.cell,path_triv _ hv,map_one,map_one]
  rw [path,dif_neg hv,extend,FreeGroup.lift_apply_of]
  exact congrArg (b.base.map n) (path_eq _ (fun i hi => clip_at v hi))

theorem extend_disk (a : α) {t : ℕ → ℕ} (ht : Valid n 1 t) :
    b.extend n (disk μ n a t) = res n t (b.edge (FreeGroup.of a)) := by
  by_cases hs : t 0 = 1
  · rw [disk_start μ a hs,b.start ht hs,point,b.extend_path]
    rfl
  by_cases he : t n = 0
  · rw [disk_end μ a ht he,map_one,b.stop ht he]
  rw [disk,dif_neg hs,dif_neg he,dif_pos ht,extend,FreeGroup.lift_apply_of]
  exact res_eq (fun _ hi => clip_at t hi) _

def glue : Morph (Loop μ) X where
  map := b.extend
  natural {m n} {f} hf x := by
    induction x using Kan.induction μ with
    | one => simp
    | inv x h => simp only [map_inv,h]
    | mul x y h k => simp only [map_mul,h,k]
    | bar v =>
      rw [res_path μ hf,map_mul,map_inv,b.extend_path,b.extend_path,b.extend_path,
        ← b.base.natural hf,BarSpace.cell,res_path _ hf,map_mul,map_inv]
    | disk a i hi =>
      rw [slit,res_disk μ hf a (step_valid _ _),b.extend_disk a ((step_valid _ _).comp hf),
        b.extend_disk a (step_valid _ _),res_comp (step_valid _ _) hf]

theorem section_glue : restrictData b.glue = b := by
  apply Data.ext
  · apply Morph.ext
    intro k
    apply FreeGroup.ext_hom
    intro t
    change b.extend k ((embed μ).map k (FreeGroup.of t)) = b.base.map k (FreeGroup.of t)
    cases t with
    | bar v =>
      rw [← path_of,show path (none G) k v.val = BarSpace.cell k v.val from rfl,embed_path,b.extend_path]
    | disk a => exact Empty.elim a
  · apply FreeGroup.ext_hom
    intro a
    change b.extend 1 (disks μ (FreeGroup.of a)) = b.edge (FreeGroup.of a)
    rw [disks_of,slit,b.extend_disk a (step_valid _ _)]
    apply res_id
    intro i hi
    unfold step
    split <;> omega

end Data

theorem glue_section (f : Morph (Loop μ) X) : (restrictData f).glue = f := by
  apply Morph.ext
  intro k
  apply FreeGroup.ext_hom
  intro t
  change (restrictData f).extend k (FreeGroup.of t) = f.map k (FreeGroup.of t)
  cases t with
  | bar v =>
    rw [← path_of,Data.extend_path]
    exact congrArg (f.map k) (embed_path μ v.val)
  | disk a t =>
    rw [← disk_of,Data.extend_disk _ _ t.property.1]
    change res k t.val (f.map 1 (disks μ (FreeGroup.of a))) = _
    rw [← f.natural t.property.1,from_disk μ a t.property.1]

/-- A map out of the cone is a map out of the target of BF → BG and
a chosen nullhomotopy of the restriction to BF. -/
def universal (μ : α → G) (X : ℕ → Type) [∀ i, Group (X i)] [Simplicial X] :
    Morph (Loop μ) X ≃ Data μ X :=
  ⟨restrictData,Data.glue,glue_section,Data.section_glue⟩

end Cofiber

end Parafree.Pro.Homology.Kan

end

/-!
## Simplicial sets and the two ordinal maps in the loop construction
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

/-- A simplicial set, using natural numbers as the skeletal objects of Δ. -/
structure Shape where
  obj (n : ℕ) : Type
  pull {m n : ℕ} (f : ℕ → ℕ) (hf : Valid m n f) : obj n → obj m
  congr {m n : ℕ} {f g : ℕ → ℕ} {hf : Valid m n f} {hg : Valid m n g}
    (h : ∀ i, i ≤ m → f i = g i) (x : obj n) : pull f hf x = pull g hg x
  ident {n : ℕ} (x : obj n) : pull id (show Valid n n id from ⟨monotone_id,le_rfl⟩) x = x
  trans {k m n : ℕ} {f g : ℕ → ℕ} (hf : Valid m n f) (hg : Valid k m g) (x : obj n) :
    pull g hg (pull f hf x) = pull (f ∘ g) (hf.comp hg) x

namespace Shape

variable {S T U : Shape} {k m n : ℕ} {f g : ℕ → ℕ}

def Reduced (S : Shape) : Prop := Nonempty (S.obj 0) ∧ Subsingleton (S.obj 0)

structure Map (S T : Shape) where
  atLevel (n : ℕ) : S.obj n → T.obj n
  natural {m n : ℕ} {f : ℕ → ℕ} (hf : Valid m n f) (x : S.obj n) :
    atLevel m (S.pull f hf x) = T.pull f hf (atLevel n x)

namespace Map

def unit (S : Shape) : Map S S where
  atLevel _ := id
  natural _ _ := rfl

def comp (b : Map T U) (a : Map S T) : Map S U where
  atLevel n x := b.atLevel n (a.atLevel n x)
  natural hf x := by rw [a.natural hf,b.natural hf]

@[ext] theorem ext {a b : Map S T} (h : ∀ n x, a.atLevel n x = b.atLevel n x) : a = b := by
  have he : a.atLevel = b.atLevel := funext fun n => funext (h n)
  cases a
  cases b
  congr

end Map

def lead (j : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => j
  | i+1 => f i + 1

theorem lead_valid (hf : Valid m n f) {j : ℕ} (hj : j ≤ 1) :
    Valid (m+1) (n+1) (lead j f) := by
  constructor
  · intro a b hab
    cases a with
    | zero =>
      cases b with
      | zero => rfl
      | succ b => simp only [lead]; omega
    | succ a =>
      cases b with
      | zero => omega
      | succ b => exact Nat.succ_le_succ (hf.1 (by omega))
  · exact Nat.succ_le_succ hf.2

abbrev lead₀ (hf : Valid m n f) := lead_valid hf (show 0 ≤ 1 by decide)
abbrev lead₁ (hf : Valid m n f) := lead_valid hf (show 1 ≤ 1 by decide)

theorem lead_zero_comp (j : ℕ) (f g : ℕ → ℕ) :
    lead j f ∘ lead 0 g = lead j (f ∘ g) := funext fun i => by cases i <;> rfl

theorem lead_one_comp (f g : ℕ → ℕ) :
    lead 0 f ∘ lead 1 g = lead 1 f ∘ lead 1 g := funext fun i => by cases i <;> rfl

theorem lead_degenerate (f : ℕ → ℕ) :
    dup 0 ∘ lead 0 f = dup 0 ∘ lead 1 f := funext fun i => by cases i <;> rfl

theorem lead_id : lead 0 id = id := funext fun i => by cases i <;> rfl

theorem lead_shift : lead 1 id = skip 0 ∘ dup 0 := by
  funext i
  cases i <;> simp [lead,dup,skip]

abbrev duplicate (S : Shape) (x : S.obj n) : S.obj (n+1) :=
  S.pull (dup 0) (dup_valid (Nat.zero_le _)) x

/-- A twisting function on a simplicial set, in the convention of the Kan loop group. -/
structure Twist (S : Shape) (X : ℕ → Type) [∀ i, Group (X i)] [Simplicial X] where
  letter {n : ℕ} : S.obj (n+1) → X n
  erase {n : ℕ} (x : S.obj n) : letter (S.duplicate x) = 1
  natural {m n : ℕ} {f : ℕ → ℕ} (hf : Valid m n f) (x : S.obj (n+1)) :
    res m f (letter x) =
      letter (S.pull _ (lead₀ hf) x) * (letter (S.pull _ (lead₁ hf) x))⁻¹

variable {X Y : ℕ → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)] [Simplicial X] [Simplicial Y]

def Twist.pre (t : Twist T X) (a : Map S T) : Twist S X where
  letter x := t.letter (a.atLevel _ x)
  erase x := by rw [duplicate,a.natural]; exact t.erase _
  natural hf x := by rw [t.natural hf,a.natural,a.natural]

def Twist.post (t : Twist S X) (a : Morph X Y) : Twist S Y where
  letter x := a.map _ (t.letter x)
  erase x := by rw [t.erase,map_one]
  natural hf x := by rw [← a.natural hf,t.natural hf,map_mul,map_inv]

end Shape

end Parafree.Pro.Homology.Kan

end

/-!
## The free simplicial group associated to a reduced simplicial set
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Shape

variable {S T U : Shape} {k m n : ℕ} {f g : ℕ → ℕ}

variable (S)

/-- Ignore the initial degeneracy in dimension n+1. -/
abbrev Letters (n : ℕ) :=
  {z : S.obj (n+1) // z ∉ Set.range (S.duplicate (n := n))}

abbrev Loops (n : ℕ) := FreeGroup (S.Letters n)

open scoped Classical in
def letter (z : S.obj (n+1)) : S.Loops n :=
  if h : z ∈ Set.range (S.duplicate (n := n)) then 1 else FreeGroup.of ⟨z,h⟩

theorem letter_of (z : S.Letters n) : S.letter z.val = FreeGroup.of z := by
  rw [letter,dif_neg z.property]

theorem erase (z : S.obj n) : S.letter (S.duplicate z) = 1 := by
  rw [letter,dif_pos ⟨z,rfl⟩]

theorem lift_apply {H : Type} [Group H] (v : S.obj (n+1) → H)
    (h : ∀ a, v (S.duplicate a) = 1) (z : S.obj (n+1)) :
    FreeGroup.lift (fun x : S.Letters n => v x.val) (S.letter z) = v z := by
  by_cases hz : z ∈ Set.range (S.duplicate (n := n))
  · obtain ⟨x,rfl⟩ := hz
    rw [erase,map_one,h]
  rw [letter,dif_neg hz,FreeGroup.lift_apply_of]

def pullGroup (hf : Valid m n f) : S.Loops n →* S.Loops m :=
  FreeGroup.lift fun x =>
    S.letter (S.pull _ (lead₀ hf) x.val) * (S.letter (S.pull _ (lead₁ hf) x.val))⁻¹

theorem pull_letter (hf : Valid m n f) (z : S.obj (n+1)) :
    S.pullGroup hf (S.letter z) =
      S.letter (S.pull _ (lead₀ hf) z) * (S.letter (S.pull _ (lead₁ hf) z))⁻¹ := by
  apply S.lift_apply (fun x =>
    S.letter (S.pull _ (lead₀ hf) x) * (S.letter (S.pull _ (lead₁ hf) x))⁻¹)
  intro x
  rw [duplicate,S.trans,S.trans,mul_inv_eq_one]
  exact congrArg S.letter (S.congr (fun i _ => congrFun (lead_degenerate f) i) x)

theorem pull_ident (n : ℕ) :
    S.pullGroup (show Valid n n id from ⟨monotone_id,le_rfl⟩) = MonoidHom.id _ := by
  let hi : Valid n n id := ⟨monotone_id,le_rfl⟩
  apply FreeGroup.ext_hom
  intro z
  have he : S.pull _ (lead₀ hi) z.val = z.val :=
    (S.congr (hg := show Valid (n+1) (n+1) id from ⟨monotone_id,le_rfl⟩)
      (fun i _ => congrFun lead_id i) _).trans (S.ident _)
  have ht : S.pull _ (lead₁ hi) z.val = S.duplicate (S.pull _ (skip_valid n 0) z.val) :=
    (S.congr (hg := (skip_valid n 0).comp (dup_valid (Nat.zero_le n)))
      (fun i _ => congrFun lead_shift i) _).trans (S.trans _ _ _).symm
  rw [← S.letter_of,S.pull_letter,he,ht,S.erase,inv_one,mul_one]
  rfl

theorem pull_trans (hf : Valid m n f) (hg : Valid k m g) :
    (S.pullGroup hg).comp (S.pullGroup hf) = S.pullGroup (hf.comp hg) := by
  apply FreeGroup.ext_hom
  intro x
  have he (j : ℕ) (hj : j ≤ 1) :
      S.pull _ (lead₀ hg) (S.pull _ (lead_valid hf hj) x.val) =
        S.pull _ (lead_valid (hf.comp hg) hj) x.val := by
    rw [S.trans]
    exact S.congr (fun i _ => congrFun (lead_zero_comp j f g) i) _
  have ht : S.pull _ (lead₁ hg) (S.pull _ (lead₀ hf) x.val) =
      S.pull _ (lead₁ hg) (S.pull _ (lead₁ hf) x.val) := by
    rw [S.trans,S.trans]
    exact S.congr (fun i _ => congrFun (lead_one_comp f g) i) _
  rw [MonoidHom.comp_apply,← S.letter_of,S.pull_letter,map_mul,map_inv,
    S.pull_letter,S.pull_letter,S.pull_letter,ht,he 0 (by decide),he 1 le_rfl,mul_inv_rev,inv_inv]
  simp only [mul_assoc,inv_mul_cancel_left]

open scoped Classical in
def pullAny (m n : ℕ) (f : ℕ → ℕ) : S.Loops n →* S.Loops m :=
  if h : Valid m n f then S.pullGroup h else 1

theorem any_clip (hf : Valid m n f) : S.pullAny m n (clip m f) = S.pullGroup hf := by
  rw [pullAny,dif_pos (clip_valid hf)]
  apply FreeGroup.ext_hom
  intro x
  have he (i : ℕ) (hi : i ≤ 1) :
      S.pull _ (lead_valid (clip_valid hf) hi) x.val = S.pull _ (lead_valid hf hi) x.val := by
    apply S.congr
    intro j hj
    cases j with
    | zero => rfl
    | succ j => simp only [lead,clip_at f (by omega : j ≤ m)]
  rw [← S.letter_of,S.pull_letter,S.pull_letter,he 0 (by decide),he 1 le_rfl]

instance loopStructure : Simplicial S.Loops where
  pull m n f := S.pullAny m n (clip m f)
  congr _ _ h := by rw [clip_eq h]
  ident n := by
    rw [S.any_clip (show Valid n n id from ⟨monotone_id,le_rfl⟩),S.pull_ident]
  trans hf hg := by
    rw [S.any_clip hg,S.any_clip hf,S.any_clip (hf.comp hg),S.pull_trans]

def universal : Twist S S.Loops where
  letter := S.letter
  erase := S.erase
  natural {m n} {f} hf x := by
    change S.pullAny m n (clip m f) _ = _
    rw [S.any_clip hf,S.pull_letter]

end Shape

end Parafree.Pro.Homology.Kan

end

/-!
## Maps out of the Kan loop group, and functoriality on spherical classes
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Shape

variable {S T U : Shape} {k m n : ℕ} {f g : ℕ → ℕ}

variable {X Y : ℕ → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)] [Simplicial X] [Simplicial Y]

namespace Twist

variable (b : Twist S X)

def lift (n : ℕ) : S.Loops n →* X n := FreeGroup.lift fun x => b.letter x.val

theorem on_letter (x : S.obj (n+1)) : b.lift n (S.letter x) = b.letter x :=
  S.lift_apply b.letter b.erase x

def descend : Morph S.Loops X where
  map := b.lift
  natural {m n} {f} hf x := by
    have he : (b.lift m).comp (res m f) = (res m f).comp (b.lift n) := by
      apply FreeGroup.ext_hom
      intro z
      rw [MonoidHom.comp_apply,MonoidHom.comp_apply,← S.letter_of,b.on_letter,b.natural hf]
      change b.lift m (S.pullAny m n (clip m f) _) = _
      rw [S.any_clip hf,S.pull_letter,map_mul,map_inv,b.on_letter,b.on_letter]
    exact DFunLike.congr_fun he x

theorem descend_letter (x : S.obj (n+1)) :
    b.descend.map n (S.letter x) = b.letter x := b.on_letter x

theorem unique (f : Morph S.Loops X)
    (he : ∀ i (x : S.obj (i+1)), f.map i (S.letter x) = b.letter x) :
    f = b.descend := by
  apply Morph.ext
  intro i
  apply FreeGroup.ext_hom
  intro x
  rw [← S.letter_of,he,b.descend_letter]

theorem descend_post (a : Morph X Y) : (b.post a).descend = a.comp b.descend := by
  symm
  apply unique
  intro i x
  change a.map i (b.descend.map i (S.letter x)) = _
  rw [b.descend_letter]
  rfl

end Twist

def Map.loops (u : Map S T) : Morph S.Loops T.Loops := (T.universal.pre u).descend

theorem Map.loops_letter (u : Map S T) (x : S.obj (n+1)) :
    u.loops.map n (S.letter x) = T.letter (u.atLevel (n+1) x) :=
  (T.universal.pre u).descend_letter _

theorem Map.loops_ident (S : Shape) : (Map.unit S).loops = Morph.ident _ := by
  symm
  exact (S.universal.pre (Map.unit S)).unique _ (fun _ _ => rfl)

theorem Map.loops_comp (u : Map S T) (v : Map T U) :
    (v.comp u).loops = v.loops.comp u.loops := by
  symm
  apply Twist.unique
  intro i x
  change v.loops.map i (u.loops.map i (S.letter x)) = _
  rw [u.loops_letter,v.loops_letter]
  rfl

theorem Twist.descend_pre (b : Twist T X) (u : Map S T) :
    (b.pre u).descend = b.descend.comp u.loops := by
  symm
  apply Twist.unique
  intro i x
  change b.descend.map i (u.loops.map i (S.letter x)) = _
  rw [u.loops_letter,b.descend_letter]
  rfl

abbrev Homotopy (S : Shape) (n : ℕ) := Pi S.Loops n

/-- On a reduced S, degree n+2 homotopy with the Kan convention. -/
abbrev Positive (S : Shape) (n : ℕ) := GroupAt S.Loops n

def Map.induced (u : Map S T) (n : ℕ) : S.Positive n →+ T.Positive n := u.loops.atGroup n

theorem Map.induced_comp (u : Map S T) (v : Map T U) (x : S.Positive n) :
    (v.comp u).induced n x = v.induced n (u.induced n x) := by
  rw [Map.induced,Map.loops_comp]
  exact u.loops.at_comp v.loops x

end Shape

end Parafree.Pro.Homology.Kan

end
