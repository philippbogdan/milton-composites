import Milton.P8.Templates
import Milton.P8.Continuity
import Milton.P9.AllDimensions

/-!
The only remaining geometric input in the sharp two-modulus result
is the one-load porous frame. Both the original dimensions and the
all-dimensional version use exactly the same tensor targets.
-/
noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 Milton.Porous

theorem responses_of_frames {d : ℕ} (hd : 2 ≤ d)
    (hf : ∀ e : V d, ‖e‖ = 1 → ∀ ε : ℝ, 0 < ε → ∃ c K, PorousFrame e ε c K)
    {κ μ : ℝ} (hk : 0 < κ) (hm : 0 < μ) {D : Tensor d}
    (hD : pd D) (hi : isotropic D κ μ) (n : ℕ) :
    ∃ c : Cell d, response c .void D (target d κ μ (loss n)) :=
  Tune.exact_below hd hD (energySource_of_frame hd hD (localTests_all d hd) hf)
    (moving .void hD) (target_pd d hk hm (loss_pos n) (loss_half n)) (target_gap hD hi hk hm n)

theorem answer_of_porousFrames (hf : PorousFrames) : Answer := by
  intro d hd κ μ hk hm
  let D := iso d κ μ
  have hi : isotropic D κ μ := iso_isotropic _ _ _
  have hD := hi.pd hk hm
  have hd' : 2 ≤ d := by omega
  choose c hc using responses_of_frames hd' (hf d hd) hk hm hD hi
  exact ⟨D,hD,hi,c,_,_,corner_of_exact hd' hi hk hm hc⟩

theorem answer10_of_porousFrames (hf : PorousFrames) : P10.Answer :=
  answer10_of_answer9 (answer_of_porousFrames hf)

theorem sharp_of_porousFrames
    (hf : ∀ d : ℕ, 2 ≤ d → ∀ e : V d, ‖e‖ = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ c K, PorousFrame e ε c K) : Sharp :=
  sharp_of_responses fun d hd _ _ hk hm _ hD hi =>
    responses_of_frames hd (hf d hd) hk hm hD hi

end Milton.P9
