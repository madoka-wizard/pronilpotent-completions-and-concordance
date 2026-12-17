module

public import Parafree.CayleyAway
import Lean.Elab.Tactic.Omega

/-!
# An estimate for the connecting path on the two far sides
-/

@[expose] public section

noncomputable section

namespace Parafree.Dehn.Cayley

open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} (C : Cayley G α)
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {w w' : FreeGroup α}

variable {C}

theorem corner (hs : C.Side a b S) (ht : C.Side a c T) (hu : C.Side b c U)
    (hx : x ∈ S) (hy : y ∈ T) (hz : z ∈ U) :
    C.dist a y ≤ C.dist a z + C.dist y x := by
  have h₁ := hs.via hx
  have h₂ := ht.via hy
  have h₃ := hu.via hz
  have h₄ := C.tri b x c
  have h₅ := C.tri x y c
  have h₆ := C.tri a x y
  have h₇ := C.tri a z b
  have h₈ := C.tri a z c
  rw [C.symm b x] at h₄
  rw [C.symm x y] at h₅ h₆
  rw [C.symm z b] at h₇
  omega

theorem crossing (hs : C.Side a b S) (ht : C.Side a c T) (hu : C.Side b c U)
    (hD : 0 < D) (hc : D ≤ C.dist p c) (he : C.Gap D T (S ∪ U))
    (hx : x ∈ T) (hy : y ∈ U)
    (hl : C.dist p x ≤ 3*D) (hr : C.dist p y ≤ 3*D) :
    ∃ z ∈ T, ∃ q ∈ U, C.dist x z ≤ 10*D ∧ C.Bypass p D z q D ∧ C.dist q y ≤ 17*D := by
  have h₁ := C.tri x p y
  rw [C.symm x p] at h₁
  by_cases hh : 10*D ≤ C.dist x c
  · obtain ⟨z,hz,hz',ha⟩ := ht.from_point hx hh
    have h₂ := C.tri x p z
    rw [C.symm x p] at h₂
    have h₃ := C.tri a x y
    obtain ⟨q,hq,hd⟩ := he _ hz
    rcases hq with hq|hq
    · have h₄ := corner hs ht hu hq hz hy
      omega
    have h₄ := C.tri q z y
    have h₅ := C.tri z x y
    rw [C.symm q z] at h₄
    rw [C.symm z x] at h₅
    exact ⟨z,hz,q,hq,hz'.le,bypass_short hd (by omega),by omega⟩
  have h₂ := C.tri c x y
  rw [C.symm c x] at h₂
  exact ⟨c,ht.dst,c,hu.dst,by omega,bypass_self (by omega) D,by omega⟩

end Parafree.Dehn.Cayley

end

/-!
## Closing a short central segment outside an open ball
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} (C : Cayley G α)
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {w w' : FreeGroup α}

variable {C}

theorem connect_different (hs : C.Side a b S) (ht : C.Side a c T) (hu : C.Side b c U)
    (hD : 0 < D) (he : C.Gap D T (S ∪ U))
    (ho : C.Outside p D T) (ho' : C.Outside p D U)
    (hx : x ∈ T) (hy : y ∈ U)
    (hl : C.dist p x ≤ 3*D) (hr : C.dist p y ≤ 3*D) : C.Bypass p D x y (28*D) := by
  obtain ⟨z,hz,q,hq,h₁,h₂,h₃⟩ := crossing hs ht hu hD (ho _ ht.dst) he hx hy hl hr
  exact (((ht.bypass ho hx hz h₁).append h₂).append (hu.bypass ho' hq hy h₃)).mono (by omega)

theorem connect_same (ht : C.Side a c T) (ho : C.Outside p D T)
    (hx : x ∈ T) (hy : y ∈ T)
    (hl : C.dist p x ≤ 3*D) (hr : C.dist p y ≤ 3*D) : C.Bypass p D x y (28*D) := by
  have hh := C.tri x p y
  rw [C.symm x p] at hh
  exact ht.bypass ho hx hy (by omega)

theorem join_arms (hs : C.Side a b S) (ht : C.Side a c T) (hu : C.Side b c U)
    (hD : 0 < D) (he : C.Gap D T (S ∪ U))
    (ho : C.Outside p D (T ∪ U)) (hl : C.Arm p D (T ∪ U) l) (hr : C.Arm p D (T ∪ U) r) :
    C.Bypass p D l r (30*D) := by
  obtain ⟨_,_,x,hx,h₁,h₂⟩ := hl
  obtain ⟨_,_,y,hy,h₃,h₄⟩ := hr
  have ho₁ : C.Outside p D T := ho.mono (fun _ e => Or.inl e)
  have ho₂ : C.Outside p D U := ho.mono (fun _ e => Or.inr e)
  have hh : C.Bypass p D x y (28*D) := by
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · exact connect_same ht ho₁ hx hy h₂ h₄
    · exact connect_different hs ht hu hD he ho₁ ho₂ hx hy h₂ h₄
    · exact (connect_different hs ht hu hD he ho₁ ho₂ hy hx h₄ h₂).sym
    exact connect_same hu ho₂ hx hy h₂ h₄
  exact ((h₁.append hh).append h₃.sym).mono (by omega)

end Parafree.Dehn.Cayley

end

/-!
## Thin triangles from a bound on the central segments
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} (C : Cayley G α)
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {w w' : FreeGroup α}

def ThinTriangles (k : ℕ) : Prop :=
  ∀ a b c S T U, C.Side a b S → C.Side a c T → C.Side b c U → C.Gap k S (T ∪ U)

/-- A bound for the radius of a geodesic admitting a short detour. -/
def DetourBound (k : ℕ) : Prop :=
  ∀ p D l r, 0 < D → C.dist l r = C.dist l p + C.dist p r →
    D ≤ C.dist p l → C.dist p l ≤ 2*D → D ≤ C.dist p r → C.dist p r ≤ 2*D →
      C.Bypass p D l r (30*D) → D ≤ k

structure Slim (D : ℕ) (S T U : Set G) : Prop where
  first : C.Gap D S (T ∪ U)
  second : C.Gap D T (S ∪ U)
  third : C.Gap D U (S ∪ T)

variable {C}

theorem Gap.mono (h : C.Gap D S T) (hk : D ≤ k) : C.Gap k S T := by
  intro p hp
  obtain ⟨z,hz,he⟩ := h p hp
  exact ⟨z,hz,he.trans hk⟩

theorem Slim.swap (h : C.Slim D S T U) : C.Slim D T S U :=
  ⟨h.second,h.first,by rw [Set.union_comm T S];exact h.third⟩

theorem Slim.cycle (h : C.Slim D S T U) : C.Slim D U S T :=
  ⟨h.third,by rw [Set.union_comm U T];exact h.first,
    by rw [Set.union_comm U S];exact h.second⟩

theorem DetourBound.shrink (h : C.DetourBound k) (hs : C.Side a b S)
    (ht : C.Side a c T) (hu : C.Side b c U)
    (hd : C.Slim D S T U) (hk : k < D) : C.Gap (D-1) S (T ∪ U) := by
  intro p hp
  by_contra hn
  have ho : C.Outside p D (T ∪ U) := by
    intro z hz
    by_contra! h'
    exact hn ⟨z,hz,by omega⟩
  have hD : 0 < D := by omega
  obtain ⟨l,r,hl,hr,he⟩ := hs.arms hp (Or.inl ht.src) (Or.inr hu.src) hd.first ho
  have hb := join_arms hs ht hu hD hd.second ho hl hr
  exact hk.not_ge (h _ _ _ _ hD he hl.1 hl.2.1 hr.1 hr.2.1 hb)

end Parafree.Dehn.Cayley

end

/-!
## Shrinking the bound for all three sides together
-/

noncomputable section

namespace Parafree.Dehn.Cayley

open scoped Classical

universe u v

variable {G : Type u} [Group G] {α : Type v} (C : Cayley G α)
    {a b c d x y z p q l r : G} {n m k i j D : ℕ} {S T U V W : Set G}
    {w w' : FreeGroup α}

variable {C}

theorem DetourBound.reduce (h : C.DetourBound k) (hs : C.Side a b S)
    (ht : C.Side a c T) (hu : C.Side b c U)
    (hd : C.Slim D S T U) : C.Gap k S (T ∪ U) := by
  induction D with
  | zero => exact hd.first.mono (Nat.zero_le _)
  | succ D ih =>
    by_cases hk : D+1 ≤ k
    · exact hd.first.mono hk
    have hh : k < D+1 := by omega
    exact ih ⟨h.shrink hs ht hu hd hh,h.shrink ht hs hu.sym hd.swap hh,
      h.shrink hu hs.sym ht.sym hd.cycle hh⟩

theorem side_le (hs : C.Side a b S) (ha : a ∈ T) (hd : C.dist a b ≤ D) :
    C.Gap D S T := by
  intro p hp
  have he := hs.via hp
  exact ⟨a,ha,by rw [C.symm];omega⟩

theorem DetourBound.thin (h : C.DetourBound k) : C.ThinTriangles k := by
  intro a b c S T U hs ht hu
  let D := C.dist a b + C.dist a c + C.dist b c
  apply h.reduce hs ht hu (D := D)
  exact ⟨side_le hs (Or.inl ht.src) (by unfold D;omega),
    side_le ht (Or.inl hs.src) (by unfold D;omega),
    side_le hu (Or.inl hs.dst) (by unfold D;omega)⟩

end Parafree.Dehn.Cayley

end
