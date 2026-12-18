import Milton.P8.Root

/-! Removing a single loading. The variational characterizations are
proved on the physical space of symmetric matrices. They also give the
two estimates needed to identify a limiting cell tensor. -/
noncomputable section
namespace Milton.P8
open Milton.Elastic Set
open scoped InnerProductSpace

variable {d : ℕ} {A U : Tensor d} {e : V d}

def adjusted (A : Tensor d) (e x : V d) : V d :=
  x - (⟪x, A e⟫_ℝ / quad A e) • e

theorem short_apply (A : Tensor d) (e x : V d) :
    short A e x = A x - (⟪x,A e⟫_ℝ / quad A e) • A e := by
  rw [short, sub_apply, smul_apply, rankOne_apply, smul_smul, real_inner_comm x (A e)]
  congr 2
  ring

theorem short_eq_apply_adjusted (A : Tensor d) (e x : V d) :
    short A e x = A (adjusted A e x) := by
  rw [short_apply, adjusted, map_sub, map_smul]

theorem short_selfAdj (hA : selfAdj A) (e : V d) : selfAdj (short A e) :=
  selfAdj_sub hA (selfAdj_smul _ (rankOne_psd _).1)

theorem short_annihilates (hA : pd A) (he : e ≠ 0) : short A e e = 0 := by
  rw [short_apply, ← quad, div_self (hA.2 e he).ne', one_smul, sub_self]

theorem short_perp (hA : pd A) (he : e ≠ 0) (x : V d) :
    ⟪e, short A e x⟫_ℝ = 0 := by
  rw [short_selfAdj hA.1 e e x, short_annihilates hA he, inner_zero_left]

theorem short_kernel_iff (hA : pd A) (he : e ≠ 0) (x : V d) :
    short A e x = 0 ↔ ∃ t : ℝ, x = t • e := by
  constructor
  · intro hx
    rw [short_eq_apply_adjusted] at hx
    have hzero : adjusted A e x = 0 :=
      pd_injective hA (hx.trans (map_zero A).symm)
    exact ⟨_, sub_eq_zero.mp hzero⟩
  · rintro ⟨t,rfl⟩
    rw [map_smul, short_annihilates hA he, smul_zero]

theorem short_primal_value (hA : pd A) (he : e ≠ 0) (x : V d) :
    quad A (adjusted A e x) = quad (short A e) x := by
  unfold quad
  rw [← short_eq_apply_adjusted, adjusted, inner_sub_left, v_inner_smul_left,
    short_perp hA he, mul_zero, sub_zero]

theorem short_psd (hA : pd A) (he : e ≠ 0) : psd (short A e) := by
  refine ⟨short_selfAdj hA.1 e, fun x => ?_⟩
  rw [← short_primal_value hA he]
  exact (pd_psd hA).2 _

theorem short_primal_bound (hA : pd A) (he : e ≠ 0) (x : V d) (t : ℝ) :
    quad (short A e) x ≤ quad A (x + t • e) := by
  have h := (pd_psd hA).2 (x + t • e - adjusted A e x)
  rw [quad_sub_vec hA.1, ← short_eq_apply_adjusted, inner_add_left,
    v_inner_smul_left, short_perp hA he, mul_zero, add_zero, ← quad,
    short_primal_value hA he] at h
  linarith

/-- The minimum over the released loading, with an attaining scalar. -/
theorem short_min (hA : pd A) (he : e ≠ 0) (x : V d) :
    IsLeast (range fun t : ℝ => quad A (x + t • e)) (quad (short A e) x) := by
  constructor
  · refine ⟨-(⟪x,A e⟫_ℝ / quad A e), ?_⟩
    dsimp only
    rw [neg_smul, ← sub_eq_add_neg]
    exact short_primal_value hA he x
  · rintro _ ⟨t, rfl⟩
    exact short_primal_bound hA he x t

theorem short_le (hA : pd A) (he : e ≠ 0) : psd (A - short A e) := by
  apply (psd_sub_iff hA.1 (short_selfAdj hA.1 e)).mpr
  intro x
  simpa using short_primal_bound hA he x 0

theorem short_dual_value (hA : pd A) (he : e ≠ 0) (x : V d) :
    quad A.inverse (short A e x) = quad (short A e) x := by
  have h : A.inverse (short A e x) = adjusted A e x := by
    rw [short_eq_apply_adjusted, inverse_apply hA]
  rw [quad, h, real_inner_comm]
  rw [← short_primal_value hA he, quad, ← short_eq_apply_adjusted]

theorem short_dual_bound (hA : pd A) (he : e ≠ 0) (x H : V d)
    (hp : ⟪e,H⟫_ℝ = 0) :
    2 * ⟪x,H⟫_ℝ - quad A.inverse H ≤ quad (short A e) x := by
  have h := (pd_psd (inverse_pd hA)).2 (H - short A e x)
  have h' : A.inverse (short A e x) = adjusted A e x := by
    rw [short_eq_apply_adjusted, inverse_apply hA]
  rw [quad_sub_vec (inverse_pd hA).1, h', short_dual_value hA he,
    adjusted, inner_sub_right, v_inner_smul_right, real_inner_comm e H,
    hp, mul_zero, sub_zero, real_inner_comm x H] at h
  linarith

/-- The maximizer uses the *whole* vector of retained readings. -/
theorem short_max (hA : pd A) (he : e ≠ 0) (x : V d) :
    IsGreatest {r | ∃ H : V d, ⟪e,H⟫_ℝ = 0 ∧
      r = 2 * ⟪x,H⟫_ℝ - quad A.inverse H} (quad (short A e) x) := by
  constructor
  · refine ⟨short A e x, short_perp hA he x, ?_⟩
    rw [short_dual_value hA he, ← quad]
    ring
  · rintro _ ⟨H, hp, rfl⟩
    exact short_dual_bound hA he x H hp

theorem short_greatest (hA : pd A) (he : e ≠ 0) (hU : selfAdj U)
    (hUA : psd (A-U)) (hUe : U e = 0) : psd (short A e - U) := by
  apply (psd_sub_iff (short_selfAdj hA.1 e) hU).mpr
  intro x
  obtain ⟨t, ht⟩ := (short_min hA he x).1
  rw [← ht]
  have h := (psd_sub_iff hA.1 hU).mp hUA (x + t • e)
  simpa [quad_line hU, show quad U e = 0 by simp [quad, hUe], hUe] using h

/-- The three inequalities at the end of the proof of Lemma87 identify the tensor. -/
theorem short_unique (hA : pd A) (he : e ≠ 0) (hU : selfAdj U)
    (hUA : psd (A-U)) (hUe : U e = 0)
    (hl : ∀ x H, ⟪e,H⟫_ℝ = 0 → 2 * ⟪x,H⟫_ℝ - quad A.inverse H ≤ quad U x) :
    U = short A e := by
  apply tensor_ext hU (short_selfAdj hA.1 e)
  intro x
  apply le_antisymm
  · exact (psd_sub_iff (short_selfAdj hA.1 e) hU).mp
      (short_greatest hA he hU hUA hUe) x
  · obtain ⟨H, hp, hval⟩ := (short_max hA he x).1
    rw [hval]
    exact hl x H hp

end Milton.P8
