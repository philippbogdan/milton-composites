import Milton.P8.Tune
import Milton.P8.Extension
import Milton.P8.Trim
import Milton.P8.DualExists

/-! Matching on the range gives equality of the full tensor, including
singular targets and the zero operator. The exterior enforces the range
and the interior controls all entries on that range. -/
noncomputable section
namespace Milton.P8
open Milton.Elastic Set
open scoped InnerProductSpace
variable {d n : ℕ} {D A T W : Tensor d} {p : Phase} {f : ℝ}
  {R : Submodule ℝ (V d)}

namespace Tune

private theorem restrict_orthonormal (b : OrthonormalBasis (Fin n) ℝ R) :
    Orthonormal ℝ (fun i => (b i : V d)) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  exact orthonormal_iff_ite.mp b.orthonormal i j

private theorem restrict_ext (b : OrthonormalBasis (Fin n) ℝ R)
    {x y : V d} (hx : x ∈ R) (hy : y ∈ R)
    (he : ∀ i, ⟪(b i : V d),x⟫_ℝ = ⟪(b i : V d),y⟫_ℝ) : x = y := by
  suffices (⟨x,hx⟩ : R) = ⟨y,hy⟩ from congrArg Subtype.val this
  apply b.repr.injective
  apply PiLp.ext
  intro i
  rw [b.repr_apply_apply,b.repr_apply_apply]
  exact he i

theorem range_entries (b : OrthonormalBasis (Fin n) ℝ R) (hw : selfAdj W) (ht : selfAdj T)
    (hwr : ∀ x, W x ∈ R) (htr : ∀ x, T x ∈ R)
    (he : ∀ i j, ⟪(b i : V d), W (b j)⟫_ℝ = ⟪(b i : V d), T (b j)⟫_ℝ) :
    W = T := by
  have hb (j) : W (b j) = T (b j) :=
    restrict_ext b (hwr _) (htr _) (fun i => he i j)
  apply ContinuousLinearMap.ext
  intro x
  apply restrict_ext b (hwr _) (htr _)
  intro i
  rw [hw,hb,← ht]

theorem source_of_joint (hd : dimOK d) (hD : pd D) (hloc : LocalTests)
    (hj : ∀ f T, 0 < f → f < 1 → pd T → strictBound p D f T → T ∈ joint p D f) :
    Source p D := by
  intro f A hf hf1 ha hs _ F H _ hε
  exact joint_insert_cubical hloc hd hD ha (hj _ _ hf hf1 ha hs)
    (fun c => dual_characterization c p) F H hε

end Tune

theorem strict_realization (hd : dimOK d) (hD : pd D)
    (hsrc : Tune.Source p D) (hmove : Moving p D) (hf : 0 < f) (hf1 : f < 1)
    (hs : strictBound p D f T)
    (hex : ExteriorAvailable p (LinearMap.range T.toLinearMap)) :
    ∃ c : Cell d, c.frac = f ∧ response c p D T ∧ (p = .void → finiteInterface c) := by
  let R := LinearMap.range T.toLinearMap
  let b := stdOrthonormalBasis ℝ R
  let u := fun i => (b i : V d)
  obtain ⟨A,ha,hsa,he,_⟩ := strict_extension hs
  have ht (x) : T x ∈ R := ⟨x,rfl⟩
  have hu (i) : Tune.load u i ∈ R := by
    cases i with
    | none => exact R.zero_mem
    | some j => exact R.add_mem (b _).property (b _).property
  have hr (i) : A (Tune.load u i) ∈ R := by
    rw [he _ (hu i)]
    exact ht _
  obtain ⟨c,W,hf',hw,hc,hwr,hentry⟩ := Tune.match_family hd hD ha hf hf1 hsa hsrc hmove
    hex (Tune.restrict_orthonormal b) hr
  have hWT : W = T := by
    apply Tune.range_entries b hw.1 hs.1.1 hwr ht
    intro i j
    rw [← he _ (b j).property]
    exact hentry i j
  exact ⟨c,hf',hWT ▸ hw,hc⟩

theorem strict_positive (hd : dimOK d) (hD : pd D)
    (hsrc : Tune.Source p D) (hmove : Moving p D) (f : ℝ) (T : Tensor d)
    (hf : 0 < f) (hf1 : f < 1) (ht : pd T) (hs : strictBound p D f T) :
    ∃ c : Cell d, c.frac = f ∧ response c p D T := by
  have hr : LinearMap.range T.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr (pd_bijective ht).2
  obtain ⟨c,hf',hw,_⟩ := strict_realization hd hD hsrc hmove hf hf1 hs
    (by rw [hr]; exact top_exterior p)
  exact ⟨c,hf',hw⟩

theorem strict_of_exteriors (hd : dimOK d) (hD : pd D)
    (hsrc : Tune.Source p D) (hmove : Moving p D)
    (hex : ∀ R : Submodule ℝ (V d), ExteriorAvailable p R)
    (hf : 0 < f) (hf1 : f < 1) : strictConclusion p D f :=
  fun _ hs => strict_realization hd hD hsrc hmove hf hf1 hs (hex _)

end Milton.P8
