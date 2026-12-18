import Milton.P8.Jump
import Milton.P8.Regression

/-! A finite convex combination of direction projections is positive definite.
Choose a moment of minimal nullity and test any surviving null vector. -/

noncomputable section
namespace Milton.P8
open Milton.Elastic Set
open scoped InnerProductSpace

variable {d : ℕ} {R M : Tensor d} {p : Phase}

private theorem direction_separates (hd : dimOK d) (p : Phase) (hR : pd R)
    {F : V d} (hne : F ≠ 0) : ∃ n, unitNormal n ∧ direction p R n F ≠ 0 := by
  obtain ⟨x,rfl⟩ := (pd_bijective hR).2 F
  have hx : x ≠ 0 := fun he => hne (by rw [he, map_zero])
  obtain ⟨n,hn,hx'⟩ := exists_not_mem_jump hd p hx
  refine ⟨n, hn, fun he => hx' ?_⟩
  rw [direction, Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal] at he
  obtain ⟨y,hy,he⟩ := he
  have hyx : y = x := pd_injective hR he
  rwa [← hyx]

private theorem moment_add_direction (hm : M ∈ moments p R) {n : X d}
    (hn : unitNormal n) :
    (1/2 : ℝ) • M + (1/2 : ℝ) • direction p R n ∈ moments p R := by
  have hn' : direction p R n ∈ moments p R :=
    subset_convexHull ℝ _ ⟨n, hn, rfl⟩
  exact convex_convexHull ℝ _ hm hn' (by norm_num) (by norm_num) (by norm_num)

private theorem kernel_strict {A B : Tensor d} (ha : psd A) (hb : psd B)
    {F : V d} (hfa : A F = 0) (hfb : B F ≠ 0) :
    LinearMap.ker ((1/2 : ℝ) • A + (1/2 : ℝ) • B).toLinearMap < LinearMap.ker A.toLinearMap := by
  have hk (x : V d) (hx : x ∈ LinearMap.ker ((1/2 : ℝ) • A + (1/2 : ℝ) • B).toLinearMap) :
      A x = 0 ∧ B x = 0 := by
    change ((1/2 : ℝ) • A + (1/2 : ℝ) • B) x = 0 at hx
    have hq : quad ((1/2 : ℝ) • A + (1/2 : ℝ) • B) x = 0 := by rw [quad, hx, inner_zero_right]
    rw [quad_add, quad_smul, quad_smul] at hq
    rw [← quad_eq_zero_iff ha, ← quad_eq_zero_iff hb]
    constructor <;> linarith [ha.2 x,hb.2 x]
  exact lt_of_le_not_ge (fun x hx => (hk x hx).1) (fun h => hfb (hk F (h hfa)).2)

theorem moments_pd_exists (hd : dimOK d) (p : Phase) (hR : pd R) :
    ∃ M ∈ moments p R, pd M := by
  classical
  let nullity (A : Tensor d) := Module.finrank ℝ (LinearMap.ker A.toLinearMap)
  have h : ∃ k : ℕ, ∃ M ∈ moments p R, nullity M = k := by
    obtain ⟨M, hm⟩ := moments_nonempty hd p R
    exact ⟨_, M, hm, rfl⟩
  obtain ⟨M, hm, heq⟩ := Nat.find_spec h
  have hp := moment_psd hm
  refine ⟨M,hm,hp.1,fun F hf => ?_⟩
  by_contra! hle
  have hz := (quad_eq_zero_iff hp F).mp (le_antisymm hle (hp.2 F))
  obtain ⟨n,hn,hfn⟩ := direction_separates hd p hR hf
  let N := (1/2 : ℝ) • M + (1/2 : ℝ) • direction p R n
  have hlt : nullity N < nullity M := Submodule.finrank_lt_finrank_of_lt
    (kernel_strict hp (direction_psd p R n) hz hfn)
  rw [heq] at hlt
  exact (Nat.find_min' h (m := nullity N) ⟨N,moment_add_direction hm hn,rfl⟩).not_gt hlt

end Milton.P8
