import Milton.P9.BlockFlux

/-!
The central stress is constant on the full core. Its bound is fixed
before the period is chosen. Only the allowed size of the perturbation
depends on that period, independently of all prescribed tile profiles.
-/
noncomputable section
namespace Milton.P9
open Milton.Elastic Set
open scoped ContDiff
open Central

theorem central_block {d : ℕ} (hd : 3 ≤ d) (S D : V d) (hD : (∑ i, column D i) = 0)
    {w : ℝ} (hw : 0 < w) (hw' : w < 1/64) (B : ℝ) (hb : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 4 ≤ M → ∃ ε : ℝ, 0 < ε ∧
      ∀ η : ℝ, 0 < η → η ≤ ε → ∀ P Q : FacePressure d M,
        (∀ i k, TileLoad i k ((M:ℝ)-6*w) ((M:ℝ)-3*w) M B (P i k)) →
        (∀ i k, TileLoad i k (3*w) (6*w) 0 B (Q i k)) →
        ∃ σ : Field d, ContDiff ℝ ∞ σ ∧ tsupport σ ⊆ bulk d M w ∧
          (∀ x, ‖σ x‖ ≤ C) ∧ (∀ x ∈ core d M w, σ x = S) ∧
          ∀ x, divStress σ x =
            -(∑ i, faceLoad (S - η • D) P i x) + ∑ i, faceLoad S Q i x := by
  obtain ⟨C,φ,hC,hr,hq⟩ := ramp_exists hw hw'
  obtain ⟨A,hA,ha⟩ := correct_side S hw hw' hb (pow_pos hC d)
  refine ⟨(2*C+1)^d*‖S‖+A+A+1,by positivity,?_⟩
  intro M hM
  have h : Size M w := ⟨by exact_mod_cast hM,hw,hw'⟩
  obtain ⟨q,ht⟩ := hq M h.Mpos
  obtain ⟨ε,hε,hsol⟩ := correct_residual hd h hb D hD
  refine ⟨ε,hε,?_⟩
  intro η hη hη' P Q hp hq
  have hP : Ready w B true P := fun i k => pressure_high h (hp i k)
  have hQ : Ready w B false Q := fun i k => pressure_low h (hq i k)
  obtain ⟨σ,hσ⟩ := ha h false Q _ hQ (ht.ready hr h false)
  obtain ⟨τ,hτ⟩ := ha h true P _ hP (ht.ready hr h true)
  obtain ⟨ρ,hρ⟩ := hsol η hη hη' P hP
  obtain ⟨z,hz⟩ := combine h hr ht hσ hτ hρ
  exact ⟨z,hz.smooth,hz.inside,hz.bound,hz.solid,hz.div⟩

end Milton.P9
