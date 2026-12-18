import Milton.P9.EnergyTune
import Milton.P9.SharpRates
import Milton.P8.Layers
import Milton.P8.ShortPath
import Milton.P8.ReleaseAt
import Milton.P8.TrimAt
import Milton.P8.DualExists

/-! A vanishing volume of pores suffices for approximation of every
positive law below the solid. The exact cells are recovered through
the energy coordinates alone. -/
noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8
variable {d : ℕ} {D : Tensor d} {κ μ : ℝ}

theorem energySource_of_frame (hd : 2 ≤ d) (hD : pd D) (hloc : LocalTestsAt d)
    (hframe : ∀ e : V d, ‖e‖ = 1 → ∀ ε : ℝ, 0 < ε → ∃ c K, PorousFrame e ε c K) :
    Tune.EnergySource D := by
  have hd' : 0 < d := by omega
  intro A ha hgap _ F H _ hε
  have hA : A ∈ joint .void D 1 :=
    joint_of_psd_sub_at hloc
      (fun {_} hb hB {_} he => short_void_at hloc hd' hD hb hB he (hframe _ he))
      hd hD hD (full_joint .void hD) ha (pd_psd hgap)
  exact joint_insert_cubical_at hloc hd' hD ha hA (fun c => dual_characterization c .void)
    F H hε

theorem target_gap (hD : pd D) (hi : isotropic D κ μ) (hk : 0 < κ) (hm : 0 < μ)
    (n : ℕ) : pd (D - target d κ μ (loss n)) := by
  refine ⟨selfAdj_sub hD.1 (target_pd d hk hm (loss_pos n) (loss_half n)).1,?_⟩
  intro F hF
  rw [quad_sub]
  exact sub_pos.mpr ((target_le hi hk (loss_half n) F).trans_lt
    (mul_lt_of_lt_one_left (hD.2 F hF) (sub_lt_self _ (loss_pos n))))

theorem sharp_of_frames
    (hloc : ∀ d : ℕ, 2 ≤ d → LocalTestsAt d)
    (hframe : ∀ d : ℕ, 2 ≤ d → ∀ e : V d, ‖e‖ = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ c K, PorousFrame e ε c K)
    (hmove : ∀ {d : ℕ} {D : Tensor d}, pd D → Moving .void D) : Sharp := by
  apply sharp_of_responses
  intro d hd κ μ hk hm D hD hi n
  exact Tune.exact_below hd hD (energySource_of_frame hd hD (hloc d hd) (hframe d hd))
    (hmove hD) (target_pd d hk hm (loss_pos n) (loss_half n)) (target_gap hD hi hk hm n)

end Milton.P9
