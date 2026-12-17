module

public import Parafree.HmlExtendFaces
import Lean.Elab.Tactic.Omega

@[expose] public section

/-!
## The prism identity on an interval indexed by cuts
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Comparison

open Contraction

variable {X Y : ℕ → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)] [Simplicial X] [Simplicial Y]
    {n : ℕ}

variable {D : Type} [AddCommGroup D]

theorem expand_alt (f : ℕ → ℕ → D) (n k : ℕ) :
    alt n (fun j => alt (k+1) (f j)) =
      alt n (fun j => alt k (f j)) + (-1 : ℤ)^k • alt n (fun j => f j k) := by
  simp only [alt_succ k,alt_add,alt_zsmul]

theorem end_terms (f : ℕ → D) (n : ℕ) :
    (-1 : ℤ)^n • alt (n+2) f =
      (-1 : ℤ)^n • alt n f + (f n - f (n+1)) := by
  rw [alt_succ (n+1),alt_succ n,pow_succ,mul_neg_one,neg_smul,add_assoc,← sub_eq_add_neg,
    smul_add,← smul_sub,sign_twice]

theorem prism_signs (a b : ℕ → ℕ → D) (c : ℕ → D)
    (hl : ∀ i j, i ≤ j → j < n → a (j+1) i = b i j)
    (hr : ∀ i j, j < i → i ≤ n → a j (i+1) = b i j)
    (hd : ∀ j, j ≤ n → a j j = c j ∧ a j (j+1) = c (j+1)) :
    alt (n+1) (fun j => alt (n+2) (a j)) + alt (n+1) (fun i => alt n (b i)) =
      c 0 - c (n+1) := by
  induction n with
  | zero =>
    simp only [alt_tail,alt_zero,sub_zero,add_zero,(hd 0 le_rfl).1,(hd 0 le_rfl).2]
  | succ n ih =>
    have h := ih (fun i j hi hj => hl i j hi (by omega)) (fun i j hi hj => hr i j hi (by omega))
      (fun j hj => hd j (by omega))
    have ht : alt (n+1) (fun j => a j (n+2)) = alt (n+1) (b (n+1)) :=
      alt_eq fun j hj => hr (n+1) j hj le_rfl
    have hu : alt (n+1) (fun i => b i n) = alt (n+1) (a (n+1)) :=
      alt_eq fun i hi => (hl i n (by omega) (by omega)).symm
    rw [alt_succ (n+1),alt_succ (n+1) (fun i => alt (n+1) (b i)),
      expand_alt a (n+1) (n+2),expand_alt b (n+1) n,ht,hu,end_terms _ (n+1),
      (hd (n+1) le_rfl).1,(hd (n+1) le_rfl).2,pow_succ _ (n+1),mul_neg_one,neg_smul,
      pow_succ _ n,mul_neg_one,neg_smul,neg_smul]
    rw [← sub_add_sub_cancel (c 0) (c (n+1)) (c (n+2)),← h]
    abel

/-- t is the number of zero vertices, with all t ≥ n+1 at the zero end. -/
def cut (i t : ℕ) := if i < t then t-1 else t

def wedgeTime (i t : ℕ) := max i t + 1

theorem cut_cut {i j : ℕ} (h : i ≤ j) (t : ℕ) :
    cut i (cut (j+1) t) = cut j (cut i t) := by
  unfold cut
  split_ifs <;> omega

theorem cut_low {i j : ℕ} (h : i ≤ j) (t : ℕ) :
    cut i (wedgeTime (j+1) t) = wedgeTime j (cut i t) := by
  unfold cut wedgeTime
  split_ifs <;> omega

theorem cut_high {i j : ℕ} (h : j < i) (t : ℕ) :
    cut (i+1) (wedgeTime j t) = wedgeTime j (cut i t) := by
  unfold cut wedgeTime
  split_ifs <;> omega

theorem cut_diag (i t : ℕ) :
    cut i (wedgeTime i t) = max i t ∧ cut (i+1) (wedgeTime i t) = max (i+1) t := by
  unfold cut wedgeTime
  split_ifs <;> omega

end Comparison

end Parafree.Pro.Homology.Kan

end

/-!
## A relative cochain contraction on the simplicial cylinder
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Comparison

open Contraction

variable {X Y : ℕ → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)] [Simplicial X] [Simplicial Y]
    {n : ℕ}

variable {D : Type} [AddCommGroup D]

abbrev Co (X : ℕ → Type) [∀ i, Group (X i)] (D : Type) [AddCommGroup D] (n : ℕ) :=
  ℕ → Ab (X n) →+ D

def EndsZero (a : Co X D n) : Prop := a 0 = 0 ∧ ∀ t, n+1 ≤ t → a t = 0

def diffTime (a : Co X D n) : Co X D (n+1) :=
  fun t => AddMonoidHom.mk' (fun x => alt (n+2) fun i => a (cut i t) (face i x))
    (fun x y => by simp only [map_add,alt_add])

theorem diffTime_eq (a : Co X D n) (t : ℕ) (x : Ab (X (n+1))) :
    diffTime a t x = alt (n+2) (fun i => a (cut i t) (face i x)) := rfl

theorem diffTime_ab (a : Co X D n) (t : ℕ) (x : X (n+1)) :
    diffTime a t (ab x) = alt (n+2) (fun i => a (cut i t) (ab (d i x))) := by
  simp only [diffTime_eq,face,abMap_apply]

theorem diffTime_twice (a : Co X D n) (t : ℕ) (x : Ab (X (n+2))) :
    diffTime (diffTime a) t x = 0 := by
  simp only [diffTime_eq]
  exact alt_twice (fun i j => a (cut i (cut j t)) (face i (face j x)))
    (fun i j h => by rw [cut_cut h,face_face h]) (n+2)

def prism (a : Co X D (n+1)) : Co X D n :=
  fun t => AddMonoidHom.mk' (fun x => alt (n+1) fun i => a (wedgeTime i t) (degen i x))
    (fun x y => by simp only [map_add,alt_add])

theorem prism_eq (a : Co X D (n+1)) (t : ℕ) (x : Ab (X n)) :
    prism a t x = alt (n+1) (fun i => a (wedgeTime i t) (degen i x)) := rfl

theorem prism_calc (a : Co X D (n+2)) (ha : EndsZero a)
    (hc : ∀ t x, diffTime a t x = 0) (t : ℕ) (x : Ab (X (n+2))) :
    diffTime (prism a) t x = a t x := by
  have he : prism (diffTime a) t x + diffTime (prism a) t x =
      a (max 0 t) x - a (max (n+3) t) x := by
    simp only [diffTime_eq,prism_eq]
    apply prism_signs
      (fun j i => a (cut i (wedgeTime j t)) (face i (degen j x)))
      (fun i j => a (wedgeTime j (cut i t)) (degen j (face i x)))
      (fun j => a (max j t) x)
    · intro i j hi hj
      rw [cut_low hi,face_degen_lt hi (by omega)]
    · intro i j hi hj
      rw [cut_high hi,face_degen_gt hi (by omega)]
    · intro j hj
      rw [(cut_diag j t).1,(cut_diag j t).2,face_degen hj,face_degen' hj]
      exact ⟨rfl,rfl⟩
  have hz : prism (diffTime a) t x = 0 :=
    alt_vanish (fun i _ => hc (wedgeTime i t) (degen i x))
  rwa [hz,zero_add,max_eq_right (Nat.zero_le _),ha.2 _ (le_max_left _ _),
    AddMonoidHom.zero_apply,sub_zero] at he

theorem end_diffTime (a : Co X D n) (x : Ab (X (n+1))) :
    diffTime a 0 x = a 0 (bd X n x) := by
  simp only [diffTime_eq,bd_apply,map_alt,cut,Nat.not_lt_zero,if_false]

theorem prism_last (a : Co X D (n+1)) (ha : EndsZero a) {t : ℕ} (ht : n+1 ≤ t) :
    prism a t = 0 := by
  apply AddMonoidHom.ext
  intro x
  rw [prism_eq,AddMonoidHom.zero_apply]
  apply alt_vanish
  intro i _
  rw [ha.2 _ (by unfold wedgeTime; omega),AddMonoidHom.zero_apply]

end Comparison

end Parafree.Pro.Homology.Kan

end

/-!
## Killing the remaining end cochain without changing its coboundary
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Comparison

open Contraction

variable {X Y : ℕ → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)] [Simplicial X] [Simplicial Y]
    {n : ℕ}

variable {D : Type} [AddCommGroup D]

theorem relative (M : Moore X) (a : Co X D (n+2)) (ha : EndsZero a)
    (hc : ∀ t x, diffTime a t x = 0)
    (h1 : ∀ z : Z X (n+1), n = 0 → prism a 0 (ab z.val) = 0) :
    ∃ b : Co X D (n+1), EndsZero b ∧ ∀ t x, diffTime b t x = a t x := by
  have he (x : Ab (X (n+2))) : prism a 0 (bd X (n+1) x) = 0 := by
    rw [← end_diffTime,prism_calc a ha hc,ha.1,AddMonoidHom.zero_apply]
  have hw : ∃ v : Ab (X n) →+ D, ∀ x, v (bd X n x) = prism a 0 x := by
    cases n with
    | zero => exact primitive_one M.paths _ he (fun z => h1 z rfl)
    | succ k => exact primitive M _ he
  obtain ⟨v,hv⟩ := hw
  let c : Co X D n := fun i => if i = 0 then v else 0
  let b : Co X D (n+1) := fun t => prism a t - diffTime c t
  refine ⟨b,⟨?_,?_⟩,?_⟩
  · apply AddMonoidHom.ext
    intro x
    change prism a 0 x - diffTime c 0 x = 0
    rw [end_diffTime,show c 0 = v from if_pos rfl,hv,sub_self]
  · intro t ht
    have hu : diffTime c t = 0 := by
      apply AddMonoidHom.ext
      intro x
      rw [diffTime_eq,AddMonoidHom.zero_apply]
      apply alt_vanish
      intro i _
      have h : cut i t ≠ 0 := by unfold cut; split <;> omega
      rw [show c (cut i t) = 0 from if_neg h,AddMonoidHom.zero_apply]
    change prism a t - diffTime c t = 0
    rw [prism_last a ha ht,hu,sub_zero]
  · intro t x
    have hv' : diffTime b t x = diffTime (prism a) t x - diffTime (diffTime c) t x := by
      simp only [diffTime_eq,b,AddMonoidHom.sub_apply,alt_sub]
    rw [hv',diffTime_twice,sub_zero,prism_calc a ha hc]

end Comparison

end Parafree.Pro.Homology.Kan

end

/-!
## Obstructions to extending a homotopy with fixed endpoints
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Comparison

open Contraction

variable {X Y : ℕ → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)] [Simplicial X] [Simplicial Y]
    {n : ℕ}

variable {f g : Semi X Y}

structure Level (f g : Semi X Y) (n : ℕ) where
  map : ℕ → X n →* Y n
  first : map 0 = f.map n
  last : ∀ t, n+1 ≤ t → map t = g.map n

namespace Level

def Next (u : Level f g n) (v : Level f g (n+1)) : Prop :=
  ∀ t i, i ≤ n+1 → ∀ x, d i (v.map t x) = u.map (cut i t) (d i x)

def Score (v : Level f g (n+1)) (a : Co X (GroupAt Y n) (n+2)) : Prop :=
  ∀ t x, Value (fun i => v.map (cut i t) (d i x)) (a t (ab x))

variable {u : Level f g n} {v : Level f g (n+1)} {a : Co X (GroupAt Y n) (n+2)}

theorem Next.score (h : u.Next v) (p : Paths Y) : ∃ a, v.Score a := by
  let b (t i : ℕ) := (v.map (cut i t)).comp (d (X := X) (n := n+1) i)
  have hc (t : ℕ) (x : X (n+2)) : Matches (fun i => b t i x) := by
    intro i j hi hj
    simp only [b,MonoidHom.comp_apply]
    rw [h _ _ (hi.trans hj), h _ _ hj,dd hi,cut_cut hi]
  choose a ha using fun t => cochain p (b t) (hc t)
  exact ⟨a,ha⟩

theorem Score.cocycle (h : v.Score a) (p : Paths Y) (t : ℕ) (z : Ab (X (n+3))) :
    diffTime a t z = 0 := by
  obtain ⟨x,rfl⟩ := ab_surjective z
  rw [diffTime_ab]
  apply Value.cocycle p (fun j i => v.map (cut i (cut j t)) (d i (d j x))) _
    (fun j => h (cut j t) (d j x))
  intro i j hi _
  rw [cut_cut hi,dd hi]

theorem Score.ends (h : v.Score a) : EndsZero a := by
  constructor
  · apply AddMonoidHom.ext
    intro x
    obtain ⟨x,rfl⟩ := ab_surjective x
    apply (h 0 x).unique
    apply Value.boundary (f.map _ x)
    intro i hi
    rw [show cut i 0 = 0 by simp [cut],v.first,f.comm _ hi]
  · intro t ht
    apply AddMonoidHom.ext
    intro x
    obtain ⟨x,rfl⟩ := ab_surjective x
    apply (h t x).unique
    apply Value.boundary (g.map _ x)
    intro i hi
    rw [v.last _ (by unfold cut; split <;> omega),g.comm _ hi]

theorem Next.zero {w : Level f g (n+2)} (h : v.Next w) : v.Score 0 := by
  intro t x
  exact Value.boundary (w.map t x) (fun i hi => h t i hi x)

def Next.sphere (h : u.Next v) (z : Z X (n+1)) (t : ℕ) : Z Y (n+1) :=
  ⟨v.map t z.val,mem_Z.mpr (fun i hi => by rw [h _ _ hi,mem_Z.mp z.property i hi,map_one])⟩

end Level

end Comparison

end Parafree.Pro.Homology.Kan

end

/-!
## Evaluation of a prism on spherical simplices
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Comparison

open Contraction

variable {X Y : ℕ → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)] [Simplicial X] [Simplicial Y]
    {n : ℕ}

variable {D : Type} [AddCommGroup D]

theorem two_faces (a : ℕ → D) {j : ℕ} (hj : j ≤ n+1)
    (h : ∀ i, i ≤ n+2 → i ≠ j → i ≠ j+1 → a i = 0) :
    alt (n+3) a = (-1 : ℤ)^j • (a j - a (j+1)) := by
  let g : ℕ → D := fun _ => 0
  have he : alt (n+3) a + alt (n+2) g = alt (j+2) a + alt (j+1) g :=
    alt_cancel (i := j+1) (by omega) (fun i hi hi' => h (i+1) (by omega) (by omega) (by omega))
  have hz (k : ℕ) : alt k g = 0 := alt_vanish (fun _ _ => rfl)
  rw [hz,hz,add_zero,add_zero] at he
  rw [he,alt_succ (j+1),alt_last (fun i hi => h i (by omega) (by omega) (by omega)),
    pow_succ,mul_neg_one,neg_smul,smul_sub,sub_eq_add_neg]

theorem telescope (a b : ℕ → D) (n : ℕ)
    (h : ∀ j, j < n → b j = (-1 : ℤ)^j • (a j - a (j+1))) :
    alt n b = a 0 - a n := by
  induction n with
  | zero => rw [alt_zero,sub_self]
  | succ n ih =>
    rw [alt_succ,ih (fun j hj => h j (by omega)),h n (by omega),sign_twice,sub_add_sub_cancel]

namespace Level

variable {f g : Semi X Y} {u : Level f g n} {v : Level f g (n+1)}
    {a : Co X (GroupAt Y n) (n+2)}

theorem Next.eval_sphere (h : u.Next v) (ha : v.Score a) (p : Paths Y)
    (z : Z X (n+1)) {j : ℕ} (hj : j ≤ n+1) :
    a (j+1) (ab (s j z.val)) = (-1 : ℤ)^j •
      (cl (h.sphere z j) - cl (h.sphere z (j+1))) := by
  let b (i : ℕ) : Z Y (n+1) :=
    if i = j then h.sphere z j else if i = j+1 then h.sphere z (j+1) else 1
  have he : Value (fun i => (b i).val) (a (j+1) (ab (s j z.val))) := by
    apply (ha (j+1) (s j z.val)).congr
    intro i hi
    by_cases h₁ : i = j
    · subst i
      rw [ds hj,show cut j (j+1) = j by unfold cut; split <;> omega,
        show b j = h.sphere z j from if_pos rfl]
      rfl
    by_cases h₂ : i = j+1
    · subst i
      rw [ds' hj,show cut (j+1) (j+1) = j+1 by simp [cut],
        show b (j+1) = h.sphere z (j+1) by simp [b]]
      rfl
    rw [show b i = 1 by simp [b,h₁,h₂]]
    by_cases hl : i < j
    · rw [lower_deg z.property hl hj,map_one]; rfl
    cases i with
    | zero => omega
    | succ i =>
      rw [upper_deg z.property (by omega : j < i) (by omega),map_one]
      rfl
  rw [← he.spheres p,two_faces _ hj (fun i _ h₁ h₂ => by simp [b,h₁,h₂])]
  simp [b]

theorem Next.eval_prism (h : u.Next v) (ha : v.Score a) (p : Paths Y) (z : Z X (n+1)) :
    prism a 0 (ab z.val) = cl (f.sphere z) - cl (g.sphere z) := by
  have hf : h.sphere z 0 = f.sphere z := Subtype.ext (DFunLike.congr_fun v.first z.val)
  have hg : h.sphere z (n+2) = g.sphere z := Subtype.ext (DFunLike.congr_fun (v.last _ le_rfl) z.val)
  rw [← hf,← hg,prism_eq]
  apply telescope (fun j => cl (h.sphere z j))
  intro j hj
  rw [degen,abMap_apply,wedgeTime,max_eq_left (Nat.zero_le _)]
  exact h.eval_sphere ha p z (by omega)

end Level

end Comparison

end Parafree.Pro.Homology.Kan

end

/-!
## Lifting all simplices on the cylinder relative to its ends
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Comparison

open Contraction

variable {X Y : ℕ → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)] [Simplicial X] [Simplicial Y]
    {n : ℕ}

namespace Level

variable {f g : Semi X Y}
variable [∀ i, IsFreeGroup (X i)]

theorem beginStage (f g : Semi X Y) (p : Paths Y) :
    ∃ (u : Level f g 0) (v : Level f g 1), u.Next v := by
  let l := (f.map 0).comp (d 0)
  let r := (g.map 0).comp (d 1)
  let t (x : X 1) := p.up (l x) * p.back (r x)
  let w := IsFreeGroup.lift fun j : IsFreeGroup.Generators (X 1) => t (IsFreeGroup.of j)
  have hl : (d 0).comp w = l := by
    apply IsFreeGroup.ext_hom
    intro j
    rw [MonoidHom.comp_apply,show w = IsFreeGroup.lift _ from rfl,IsFreeGroup.lift_of]
    simp only [t,map_mul,p.left,p.back0,mul_one]
  have hr : (d 1).comp w = r := by
    apply IsFreeGroup.ext_hom
    intro j
    rw [MonoidHom.comp_apply,show w = IsFreeGroup.lift _ from rfl,IsFreeGroup.lift_of]
    simp only [t,map_mul,p.right,p.back1,one_mul]
  let u : Level f g 0 := ⟨fun i => if i = 0 then f.map 0 else g.map 0,if_pos rfl,
    fun i hi => if_neg (by omega)⟩
  let v : Level f g 1 := ⟨fun i => if i = 0 then f.map 1 else if i = 1 then w else g.map 1,
    if_pos rfl,fun i hi => by rw [if_neg (by omega),if_neg (by omega)]⟩
  refine ⟨u,v,?_⟩
  intro t i hi x
  by_cases ht : t = 0
  · subst t
    rw [v.first,f.comm _ hi,show cut i 0 = 0 by simp [cut],u.first]
  by_cases hc : t = 1
  · subst t
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact DFunLike.congr_fun hl x
    · exact DFunLike.congr_fun hr x
  rw [v.last _ (by omega),g.comm _ hi,u.last _ (by unfold cut; split <;> omega)]

theorem liftZero (v : Level f g (n+1)) (h : v.Score 0) :
    ∃ w : Level f g (n+2), v.Next w := by
  choose z hz using fun t =>
    full_lift (fun i => (v.map (cut i t)).comp (d i)) (h t)
  let w : Level f g (n+2) :=
    ⟨fun i => if i = 0 then f.map (n+2) else if n+3 ≤ i then g.map (n+2) else z i,
      if_pos rfl,fun i hi => by rw [if_neg (by omega),if_pos hi]⟩
  refine ⟨w,?_⟩
  intro t i hi x
  by_cases ht : t = 0
  · subst t
    rw [w.first,f.comm _ hi,show cut i 0 = 0 by simp [cut],v.first]
  by_cases hl : n+3 ≤ t
  · rw [w.last _ hl,g.comm _ hi,v.last _ (by unfold cut; split <;> omega)]
  rw [show w.map t = z t by simp [w,ht,hl]]
  exact hz t i hi x

variable {u : Level f g n} {v : Level f g (n+1)}

theorem Next.improve (h : u.Next v) (M : Moore X) (p : Paths Y)
    (he : ∀ z : Z X 1, cl (f.sphere z) = cl (g.sphere z)) :
    ∃ (v' : Level f g (n+1)) (w : Level f g (n+2)), u.Next v' ∧ v'.Next w := by
  obtain ⟨a,ha⟩ := h.score p
  have hh (z : Z X (n+1)) (hn : n = 0) : prism a 0 (ab z.val) = 0 := by
    subst n
    rw [h.eval_prism ha p,he,sub_self]
  obtain ⟨b,hb,hb'⟩ := relative M a ha.ends (ha.cocycle p) hh
  choose k hk hs using fun t => patch p (v.map t) (-(b t))
  let v' : Level f g (n+1) :=
    ⟨k,(hs 0 (by rw [hb.1,neg_zero])).trans v.first,
     fun i hi => (hs i (by rw [hb.2 i hi,neg_zero])).trans (v.last i hi)⟩
  have hv : v'.Score 0 := by
    intro t x
    have hu := change_value p _ (fun i => k (cut i t) (d i x))
      (fun i => (-(b (cut i t))) (ab (d i x))) (fun i => hk _ _) (ha t x)
    have heq : alt (n+3) (fun i => (-(b (cut i t))) (ab (d i x))) = -a t (ab x) := by
      rw [← hb',diffTime_ab]
      simp only [AddMonoidHom.neg_apply,alt,smul_neg,Finset.sum_neg_distrib]
    rw [heq,neg_add_cancel] at hu
    exact hu
  obtain ⟨w,hw⟩ := liftZero v' hv
  exact ⟨v',w,fun t i hi x => ((hk t).faces i hi x).trans (h t i hi x),hw⟩

end Level

end Comparison

end Parafree.Pro.Homology.Kan

end

/-!
## A comparison theorem for connected simplicial groups with free Moore homology
-/

noncomputable section

namespace Parafree.Pro.Homology.Kan

namespace Comparison

open Contraction

variable {X Y : ℕ → Type} [∀ i, Group (X i)] [∀ i, Group (Y i)] [Simplicial X] [Simplicial Y]
    {n : ℕ}

variable [∀ i, IsFreeGroup (X i)] (M : Moore X) (p : Paths Y)
    {f g : Semi X Y}

include M p in
theorem uniqueness (he : ∀ z : Z X 1, cl (f.sphere z) = cl (g.sphere z)) (z : Z X (n+1)) :
    cl (f.sphere z) = cl (g.sphere z) := by
  have hh (i : ℕ) : ∃ (u : Level f g i) (v : Level f g (i+1)), u.Next v := by
    induction i with
    | zero => exact Level.beginStage f g p
    | succ i ih =>
      obtain ⟨_,_,h⟩ := ih
      obtain ⟨v,w,_,hw⟩ := h.improve M p he
      exact ⟨v,w,hw⟩
  obtain ⟨_,_,h⟩ := hh n
  obtain ⟨_,_,hv,hw⟩ := h.improve M p he
  have h0 := hv.eval_prism hw.zero p z
  have hp : prism (0 : Co X (GroupAt Y n) (n+2)) 0 (ab z.val) = 0 := alt_vanish (fun _ _ => rfl)
  rw [hp] at h0
  exact sub_eq_zero.mp h0.symm

include M in
theorem equal_id {f : Semi X X} (he : ∀ z : Z X 1, cl (f.sphere z) = cl z)
    (z : Z X (n+1)) : cl (f.sphere z) = cl z :=
  uniqueness M M.paths (f := f) (g := Semi.ofMorph (Morph.ident X)) he z

omit [∀ i, IsFreeGroup (X i)] in
theorem cl_surj (a : GroupAt X n) : ∃ z, cl z = a := by
  obtain ⟨x,hx⟩ := cls_surj a.toMul
  exact ⟨x,congrArg Additive.ofMul hx⟩

omit [∀ i, IsFreeGroup (X i)] in
theorem Semi.respects (f : Semi X Y) {z w : Z X (n+1)} (he : cl z = cl w) :
    cl (f.sphere z) = cl (f.sphere w) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change q (f.map _ z.val) = q (f.map _ w.val)
  rw [← mul_inv_eq_one,← map_inv,← map_mul,← map_inv,← map_mul,q_one]
  have hb : z.val * w.val⁻¹ ∈ B X (n+1) := by
    rw [← q_one,map_mul,map_inv,mul_inv_eq_one]
    exact congrArg (fun x : GroupAt X n => x.toMul.val) he
  obtain ⟨y,hy,hy'⟩ := mem_B.mp hb
  refine mem_B.mpr ⟨f.map _ y,fun i hi => ?_,by rw [f.comm _ (Nat.zero_le _),hy']⟩
  rw [f.comm _ (by omega),hy i hi,map_one]

variable [∀ i, IsFreeGroup (Y i)] (N : Moore Y)

include M N in
/-- A simplicial map giving an isomorphism in degree one gives
isomorphisms in all positive degrees. -/
theorem compare (u : Morph X Y) (e : GroupAt X 0 ≃+ GroupAt Y 0)
    (h : ∀ z, u.atGroup 0 z = e z) (n : ℕ) :
    Function.Bijective (u.atGroup n) := by
  let f := Semi.ofMorph u
  obtain ⟨g,hg⟩ := semi_exists N M.paths e.symm.toAddMonoidHom
  have hf (z : Z X 1) : cl (f.sphere z) = e (cl z) := h (cl z)
  have hx (z : Z X 1) : cl ((g.comp f).sphere z) = cl z :=
    (hg (f.sphere z)).trans ((congrArg e.symm (hf z)).trans (e.symm_apply_apply _))
  have hy (z : Z Y 1) : cl ((f.comp g).sphere z) = cl z :=
    (hf (g.sphere z)).trans ((congrArg e (hg z)).trans (e.apply_symm_apply _))
  constructor
  · intro a b hab
    obtain ⟨z,rfl⟩ := cl_surj a
    obtain ⟨w,rfl⟩ := cl_surj b
    have hc : cl (f.sphere z) = cl (f.sphere w) := hab
    exact (equal_id M hx z).symm.trans ((g.respects hc).trans (equal_id M hx w))
  · intro a
    obtain ⟨z,rfl⟩ := cl_surj a
    exact ⟨cl (g.sphere z),equal_id N hy z⟩

end Comparison

end Parafree.Pro.Homology.Kan

end
