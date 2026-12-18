import Milton.P8.Perturb

/-! Scalar estimates for finite signed changes of volume and energy.
The uncovered part is charged at the solid cost. The complementary
test also pays the square fluctuation estimate for the exterior. -/
noncomputable section
namespace Milton.P8.Tune
open Milton.Elastic Filter Topology
variable {d : ℕ} {ι J : Type} [Fintype J]

structure Budget (D : Tensor d) (F H : ι → V d) (ρ ε : ℝ) : Prop where
  positive : 0 < ρ
  upper : ∀ i, ρ * (1 + quad D (F i)) ≤ ε
  lower : ∀ i, ρ * (1 + quad D.inverse (H i) + ‖D.inverse‖ * ‖H i‖ ^ 2) ≤ ε

theorem budget_exists [Finite ι] (D : Tensor d) (F H : ι → V d)
    {ε : ℝ} (he : 0 < ε) : ∃ ρ, Budget D F H ρ ε := by
  have h : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ := self_mem_nhdsWithin
  have hlim : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh (g : ι → ℝ) : ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ i, ρ * g i ≤ ε :=
    eventually_all.mpr fun i => ((hlim.mul_const (g i)).eventually_lt_const
      (by simpa using he)).mono fun _ hi => hi.le
  obtain ⟨ρ,hρ,hu,hl⟩ := (h.and ((hh (fun i => 1 + quad D (F i))).and
    (hh (fun i => 1 + quad D.inverse (H i) + ‖D.inverse‖ * ‖H i‖ ^ 2)))).exists
  exact ⟨ρ,hρ,hu,hl⟩

/-- Sum the same signed estimate over the patch family. Neither w nor
t has a sign restriction, so the lemma also applies to complementary
readings with both signs reversed. -/
theorem sum_trials (s u z b : J → ℝ) (w B V g C t e : ℝ)
    (hs : ∀ j, 0 ≤ s j) (h : ∀ j, w * u j + z j ≤ C + t * b j + e) :
    w * (g - ∑ j, s j * (1 - u j)) + (B - (∑ j, s j * V) + ∑ j, s j * z j) ≤
      w * (g - ∑ j, s j) + B - (∑ j, s j) * V +
        (∑ j, s j) * C + t * (∑ j, s j * b j) + e * (∑ j, s j) := by
  have h' : ∑ j, (w * (s j * u j) + s j * z j) ≤
      ∑ j, (s j * C + t * (s j * b j) + e * s j) := by
    apply Finset.sum_le_sum
    intro j _
    linarith only [mul_le_mul_of_nonneg_left (h j) (hs j)]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul] at h'
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,← Finset.sum_mul]
  linarith only [h']

variable {ρ ε w f g s v u c T t b y z B E : ℝ}

theorem upper_estimate (hρ : 0 ≤ ρ) (he : 0 ≤ ε) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hg : g ≤ 1) (hs : 1 - ρ ≤ s) (hs1 : s ≤ 1) (hu : 0 ≤ u)
    (hT : 0 ≤ T) (hb : ρ * (1 + u) ≤ ε)
    (h : w * y + z ≤ w * (g-s) + g*u - s*u + s*T + t*b + 2*ε*s) :
    w*y + z ≤ T + t*b + 3*ε := by
  have hgs : g-s ≤ ρ := by linarith
  have h1 : (g-s)*(w+u) ≤ ρ*(1+u) :=
    (mul_le_mul_of_nonneg_right hgs (add_nonneg hw hu)).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left hw1 _) hρ)
  have h2 := mul_le_of_le_one_left hT hs1
  have h3 := mul_le_of_le_one_right he hs1
  linarith only [h1,h2,h3,h,hb]

theorem lower_estimate (hρ : 0 ≤ ρ) (he : 0 ≤ ε) (hw : 0 ≤ w) (hw1 : w ≤ 1)
    (hf : f ≤ 1) (hg : 1 - ρ ≤ g) (hs : 1 - ρ ≤ s) (hs1 : s ≤ 1)
    (hv : 0 ≤ v) (hT : 0 ≤ T) (hb : ρ * (1 + v + c) ≤ ε)
    (hB : B ≤ v + ρ * c) (hz : 2*T - E ≤ z)
    (h : -w * y + E ≤ -w * (g-s) + B - s*v + s*(T-w*f) + -t*b + 3*ε*s) :
    w*f + T + t*b - 4*ε ≤ w*y + z := by
  have h1 : w * (1-g) ≤ ρ := by
    calc
      _ ≤ w * ρ := mul_le_mul_of_nonneg_left (by linarith only [hg]) hw
      _ ≤ ρ := mul_le_of_le_one_left hρ hw1
  have h2 := mul_nonneg (sub_nonneg.mpr hs1)
    (add_nonneg (mul_nonneg hw (sub_nonneg.mpr hf)) hT)
  have h3 := mul_le_mul_of_nonneg_right (show 1-s ≤ ρ by linarith only [hs]) hv
  have h4 := mul_le_of_le_one_right he hs1
  linarith only [h1,h2,h3,h4,hB,hz,h,hb]

end Milton.P8.Tune
