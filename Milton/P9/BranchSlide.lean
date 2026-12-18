import Milton.P9.NodeSupport

/-!
The pointwise bounds give integral estimates on each node. The cost of
the compact correction is bounded on the whole space. The bending cost
on the chosen mesh is proportional to the square of the rod spacing.
-/
noncomputable section
namespace Milton.P9.Branch.Cell
open Milton.Elastic Milton.P9.Joint MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

variable {d : ℕ} {i : Fin d} {p q g : ℝ → ℝ} {B C : ℝ} {σ : Field d}

theorem integral_bound {S : Set (X d)} (hs : IsClosed S) (ht : S ⊆ barBox d)
    {f : Field d} (hb : ∀ x ∈ S, ‖f x‖ ≤ C) :
    (∫ x in S, ‖f x‖^2) ≤ volume.real (barBox d) * C^2 := by
  have hf : volume (barBox d) ≠ ⊤ :=
    (show IsCompact (barBox d) from isCompact_Icc).measure_lt_top.ne
  have he : volume S ≠ ⊤ := ne_top_of_le_ne_top hf (measure_mono ht)
  calc
    _ ≤ ∫ _x in S, C^2 := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
        (integrableOn_const he) ?_
      filter_upwards [ae_restrict_mem hs.measurableSet] with x hx using
        pow_le_pow_left₀ (norm_nonneg _) (hb x hx) _
    _ ≤ _ := by
      rw [setIntegral_const,smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (measureReal_mono ht hf) (sq_nonneg _)

theorem stress_energy (h : Routed i p q σ C) :
    (∫ x, ‖σ x‖^2) ≤ volume.real (barBox d) * C^2 := by
  have ho (x : X d) (hx : x ∉ barBox d) : ‖σ x‖^2 = 0 := by
    have he : x ∉ tsupport σ := fun h' => hx (interior_subset (h.regular.inside h'))
    rw [image_eq_zero_of_notMem_tsupport he,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero ho]
  exact integral_bound isClosed_Icc Subset.rfl (fun x _ => h.bound x)

theorem slide_energy (i : Fin d) {A : ℝ} (hA : 0 < A) {ψ : Fin d → ℝ → ℝ}
    (hψ : ∀ k, Slide (start k) (stop k) A (ψ k))
    {n : ℕ} {u v : Fin (2^n) → ℝ} (hr : Rod (2^n) B q g u v)
    (w : ℝ) (z : X d) (hz : z i = 0) :
    ∃ f : X d → X d, ContDiff ℝ ∞ f ∧ (∀ x, x i ≤ -3/4 → f x = 0) ∧
      (∀ x, -1/2 ≤ x i → f x = z) ∧
      (∫ x in mesh i u v w, ‖sym (jac f x)‖^2) ≤
        volume.real (barBox d) * (d * A * ‖dyad i i‖)^2 * ‖z‖^2 / 4^n := by
  obtain ⟨f,hf,hl,hr',hb⟩ := mesh_bend i hA hψ hr w z hz
  refine ⟨f,hf,hl,hr',?_⟩
  have he : ((↑((2:ℕ)^n) : ℝ)⁻¹)^2 = ((4:ℝ)^n)⁻¹ := by
    rw [inv_pow,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,Nat.mul_comm,pow_mul]
    norm_num
  refine (integral_bound (f := fun x => sym (jac f x)) mesh_closed (fun _ hx => hx.1) hb).trans_eq ?_
  rw [mul_pow (_ * ‖dyad i i‖) _ 2,he]
  ring

end Milton.P9.Branch.Cell
