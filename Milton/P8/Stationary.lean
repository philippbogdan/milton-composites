import Milton.P8.Tensor

/-!
Finite-dimensional layer calculation for any jump subspace.
The two child laws may have kernels. Homogeneity of a minimizing pair
allows a variation with an arbitrary real coefficient, so no inverse
is used in either direction of the stationarity criterion.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic
open scoped InnerProductSpace

variable {d : ℕ} {p : Phase} {A B D U : Tensor d} {t f : ℝ}
variable {K : Submodule ℝ (V d)} {F j : V d}

def layerStationary (K : Submodule ℝ (V d)) (A B U : Tensor d) (t : ℝ)
    (F j : V d) : Prop :=
  j ∈ K ∧ A (F + (1-t) • j) - B (F - t • j) ∈ Kᗮ ∧
  t • A (F + (1-t) • j) + (1-t) • B (F - t • j) = U F

theorem layer_work (t : ℝ) (H k X Y : V d) :
    t * ⟪H + (1-t) • k, X⟫_ℝ + (1-t) * ⟪H - t • k, Y⟫_ℝ =
    ⟪H, t • X + (1-t) • Y⟫_ℝ + t * (1-t) * ⟪k, X - Y⟫_ℝ := by
  simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right,
    v_inner_smul_left, v_inner_smul_right]
  ring

theorem layerStationary.work (h : layerStationary K A B U t F j) (H k : V d) (hk : k ∈ K) :
    t * ⟪H + (1-t) • k, A (F + (1-t) • j)⟫_ℝ +
      (1-t) * ⟪H - t • k, B (F - t • j)⟫_ℝ = ⟪H, U F⟫_ℝ := by
  rw [layer_work, h.2.2, (K.mem_orthogonal _).mp h.2.1 k hk, mul_zero, add_zero]

theorem layerStationary.value (h : layerStationary K A B U t F j) :
    t * quad A (F + (1-t) • j) + (1-t) * quad B (F - t • j) = quad U F :=
  h.work F j h.1

theorem layerStationary.minimum (h : layerStationary K A B U t F j)
    (hA : psd A) (hB : psd B) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    IsLeast {r | ∃ k ∈ K, r =
      t * quad A (F + (1-t) • k) + (1-t) * quad B (F - t • k)} (quad U F) := by
  refine ⟨⟨j,h.1,h.value.symm⟩,?_⟩
  rintro _ ⟨k,hk,rfl⟩
  have ha := mul_nonneg ht (hA.2 ((F + (1-t) • k) - (F + (1-t) • j)))
  have hb := mul_nonneg (sub_nonneg.mpr ht1) (hB.2 ((F - t • k) - (F - t • j)))
  rw [quad_sub_vec hA.1] at ha
  rw [quad_sub_vec hB.1] at hb
  have hw := h.work F k hk
  change _ = quad U F at hw
  linarith only [ha,hb,hw,h.value]

private theorem linear_eq_zero {a b : ℝ} (h : ∀ s : ℝ, 0 ≤ a + 2 * s * b) : b = 0 := by
  by_contra hb
  let s := -(a+1)/(2*b)
  have he : s * (2*b) = -(a+1) := div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hb)
  linarith only [h s, he]

theorem work_of_layer_minimum (hA : selfAdj A) (hB : selfAdj B) (hU : selfAdj U)
    (h : ∀ H, IsLeast {r | ∃ k ∈ K, r =
      t * quad A (H + (1-t) • k) + (1-t) * quad B (H - t • k)} (quad U H))
    (hj : j ∈ K)
    (he : quad U F = t * quad A (F + (1-t) • j) + (1-t) * quad B (F - t • j))
    (H k : V d) (hk : k ∈ K) :
    t * ⟪H + (1-t) • k, A (F + (1-t) • j)⟫_ℝ +
      (1-t) * ⟪H - t • k, B (F - t • j)⟫_ℝ = ⟪H, U F⟫_ℝ := by
  apply sub_eq_zero.mp
  apply linear_eq_zero (a := t * quad A (H + (1-t) • k) +
    (1-t) * quad B (H - t • k) - quad U H)
  intro s
  have hp := (h (H + s • F)).2
    ⟨k + s • j, K.add_mem hk (K.smul_mem s hj),rfl⟩
  have ha : H + s • F + (1-t) • (k + s • j) =
      H + (1-t) • k + s • (F + (1-t) • j) := by
    rw [smul_add, smul_add, smul_comm (1-t) s j, add_add_add_comm]
  have hb : H + s • F - t • (k + s • j) =
      H - t • k + s • (F - t • j) := by
    rw [smul_add, smul_sub, smul_comm t s j, add_sub_add_comm]
  rw [ha, hb, quad_line hA, quad_line hB, quad_line hU, he] at hp
  linarith only [hp]

theorem layer_stationary_iff_minimum (K : Submodule ℝ (V d))
    (hA : psd A) (hB : psd B) (hU : selfAdj U) (ht : 0 < t) (ht1 : t < 1) :
    (∀ F, ∃ j, layerStationary K A B U t F j) ↔
    ∀ F, IsLeast {r | ∃ j ∈ K, r =
      t * quad A (F + (1-t) • j) + (1-t) * quad B (F - t • j)} (quad U F) := by
  constructor
  · intro h F
    obtain ⟨_,hj⟩ := h F
    exact hj.minimum hA hB ht.le ht1.le
  · intro h F
    obtain ⟨j,hj,he⟩ := (h F).1
    have hw := work_of_layer_minimum hA.1 hB.1 hU h hj he
    refine ⟨j,hj,?_,?_⟩
    · rw [Submodule.mem_orthogonal]
      intro k hk
      have h0 := hw 0 k hk
      rw [layer_work, inner_zero_left, inner_zero_left, zero_add] at h0
      exact (mul_eq_zero.mp h0).resolve_left (mul_pos ht (sub_pos.mpr ht1)).ne'
    · apply ext_inner_left ℝ
      intro H
      have h0 := hw H 0 (K.zero_mem)
      rwa [layer_work, inner_zero_left, mul_zero, add_zero] at h0

theorem Layers.psd (hD : pd D) (h : Layers p D f A) : psd A := by
  induction h with
  | start => exact psd_zero
  | step _ ht ht1 _ hU hm ih =>
    refine ⟨hU,fun F => ?_⟩
    obtain ⟨j,_,he⟩ := (hm F).1
    rw [he]
    exact add_nonneg (mul_nonneg ht.le (ih.2 _))
      (mul_nonneg (sub_nonneg.mpr ht1.le) ((pd_psd hD).2 _))

end Milton.P8
