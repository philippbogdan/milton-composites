import Milton.Defs.Bounds
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
Separation in each of the four signed coordinate systems. A feasible
point over the prescribed bulk excludes a vertical separating line.
Thus testing all *finite* nonnegative slopes suffices, even at either
extreme bulk. No uniform upper bound on these slopes is assumed.
-/

noncomputable section
namespace Milton.Bounds

open Set

abbrev Plane := ℝ × ℝ

def Positive (R : Set Plane) : Prop :=
  ∀ p ∈ R, 0 < p.1 ∧ 0 < p.2

/-- A single mixture gives all four bounds simultaneously. -/
def Blends (R : Set Plane) : Prop :=
  ∀ p ∈ R, ∀ q ∈ R, ∀ t ∈ Icc (0:ℝ) 1, ∃ z ∈ R, ∀ σ,
    power σ z.1 ≤ t * power σ p.1 + (1-t) * power σ q.1 ∧
    power σ z.2 ≤ t * power σ p.2 + (1-t) * power σ q.2

def weights (ε η : Sign) (r : ℝ) (p : Plane) :=
  r * power ε p.1 + power η p.2

def Supports (R : Set Plane) (H : Sign → Sign → ℝ → ℝ) : Prop :=
  ∀ ε η r, 0 ≤ r → IsGLB (weights ε η r '' R) (H ε η r)

theorem power_pos (σ : Sign) {a : ℝ} (ha : 0 < a) : 0 < power σ a := by
  cases σ
  · exact ha
  · exact inv_pos.mpr ha

variable {R : Set Plane} {H : Sign → Sign → ℝ → ℝ}

theorem Positive.first (hp : Positive R) (ε : Sign) :
    ContinuousOn (fun p : Plane => power ε p.1) R := by
  cases ε
  · exact continuous_fst.continuousOn
  · exact continuous_fst.continuousOn.inv₀ fun p h => (hp p h).1.ne'

theorem Positive.second (hp : Positive R) (η : Sign) :
    ContinuousOn (fun p : Plane => power η p.2) R := by
  cases η
  · exact continuous_snd.continuousOn
  · exact continuous_snd.continuousOn.inv₀ fun p h => (hp p h).2.ne'

theorem supports_inf (hc : IsCompact R) (hp : Positive R) (hn : R.Nonempty) :
    Supports R (fun ε η r => sInf (weights ε η r '' R)) := by
  intro ε η r _
  have h := hc.image_of_continuousOn
    ((continuousOn_const.mul (hp.first ε)).add (hp.second η) :
      ContinuousOn (weights ε η r) R)
  exact isGLB_csInf (hn.image _) h.bddBelow

private def upper (R : Set Plane) (ε η : Sign) : Set Plane :=
  {z | ∃ p ∈ R, power ε p.1 ≤ z.1 ∧ power η p.2 ≤ z.2}

private theorem upper_closed (hc : IsCompact R) (hp : Positive R) (ε η : Sign) :
    IsClosed (upper R ε η) := by
  let _ : CompactSpace R := isCompact_iff_compactSpace.mp hc
  let S : Set (Plane × R) :=
    {x | power ε x.2.val.1 ≤ x.1.1 ∧ power η x.2.val.2 ≤ x.1.2}
  have he : upper R ε η = Prod.fst '' S := by
    ext z
    constructor
    · rintro ⟨p,hp,h⟩
      exact ⟨(z,⟨p,hp⟩),h,rfl⟩
    · rintro ⟨⟨z,⟨p,hp⟩⟩,h,rfl⟩
      exact ⟨p,hp,h⟩
  rw [he]
  apply isClosedMap_fst_of_compactSpace
  have h₁ := (continuousOn_iff_continuous_domRestrict.mp (hp.first ε)).comp
    (continuous_snd : Continuous (Prod.snd : Plane × R → R))
  have h₂ := (continuousOn_iff_continuous_domRestrict.mp (hp.second η)).comp
    (continuous_snd : Continuous (Prod.snd : Plane × R → R))
  exact (isClosed_le h₁ (continuous_fst.fst)).inter (isClosed_le h₂ continuous_fst.snd)

private theorem upper_convex (hm : Blends R) (ε η : Sign) :
    Convex ℝ (upper R ε η) := by
  rintro u ⟨p,hp,hp₁,hp₂⟩ v ⟨q,hq,hq₁,hq₂⟩ a b ha hb hab
  obtain ⟨z,hz,h⟩ := hm p hp q hq a ⟨ha,by linarith⟩
  have he : 1 - a = b := by linarith
  rw [he] at h
  refine ⟨z,hz,(h ε).1.trans ?_,(h η).2.trans ?_⟩
  · exact add_le_add (mul_le_mul_of_nonneg_left hp₁ ha) (mul_le_mul_of_nonneg_left hq₁ hb)
  · exact add_le_add (mul_le_mul_of_nonneg_left hp₂ ha) (mul_le_mul_of_nonneg_left hq₂ hb)

private theorem linear_plane (f : Plane →L[ℝ] ℝ) (x y : ℝ) :
    f (x,y) = f (1,0) * x + f (0,1) * y := by
  have h : (x,y) = x • ((1,0) : Plane) + y • ((0,1) : Plane) := by
    ext <;> simp
  rw [h, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    mul_comm x, mul_comm y]

/-- In a given signed chart the supporting inequalities imply that some
admissible pair lies weakly below the proposed pair in both coordinates. -/
theorem dominates_of_supports (hc : IsCompact R) (hp : Positive R) (hm : Blends R)
    (hh : Supports R H) {a b v : ℝ} (hx : (a,b) ∈ R) (ε η : Sign)
    (hv : ∀ r, 0 ≤ r → H ε η r - r * power ε a ≤ v) :
    ∃ p ∈ R, power ε p.1 ≤ power ε a ∧ power η p.2 ≤ v := by
  change (power ε a,v) ∈ upper R ε η
  by_contra hn
  obtain ⟨f,c,hf,hg⟩ := geometric_hahn_banach_point_closed
    (upper_convex hm ε η) (upper_closed hc hp ε η) hn
  let A := f (1,0)
  let B := f (0,1)
  let x := power ε a
  let y := power η b
  have hlo : A*x + B*v < c := (linear_plane f x v) ▸ hf
  have hhi (w : ℝ) (hw : x ≤ w) : c < A*w + B*y := by
    rw [show A*w + B*y = f (w,y) from (linear_plane f _ _).symm]
    exact hg _ ⟨(a,b),hx,hw,le_rfl⟩
  have hxy := hhi x le_rfl
  have hyv : v < y := lt_of_not_ge fun ht => hn ⟨(a,b),hx,le_rfl,ht⟩
  have hB : 0 < B := by
    by_contra! h
    linarith [mul_le_mul_of_nonpos_left hyv.le h]
  have hA : 0 ≤ A := by
    by_contra! hnA
    let t := (A*x + B*y - c) / (-A)
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hxy.le) (neg_nonneg.mpr hnA.le)
    have ht' : t * (-A) = A*x + B*y - c := div_mul_cancel₀ _ (neg_ne_zero.mpr hnA.ne)
    linarith [hhi (x+t) (le_add_of_nonneg_right ht)]
  have hr := div_nonneg hA hB.le
  have hl : c / B ≤ H ε η (A/B) := by
    apply (hh ε η (A/B) hr).2
    rintro _ ⟨p,hp,rfl⟩
    have hs := hg (power ε p.1,power η p.2) ⟨p,hp,le_rfl,le_rfl⟩
    rw [linear_plane] at hs
    change c < A * power ε p.1 + B * power η p.2 at hs
    unfold weights
    field_simp
    linarith
  have hu : H ε η (A/B) ≤ A/B * x + v := by linarith [hv (A/B) hr]
  have hs := hl.trans hu
  field_simp at hs
  linarith

end Milton.Bounds
