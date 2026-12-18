import Milton.P9.BarLimit
import Milton.P9.FixedJoint

namespace Milton.P9
open Milton.Elastic Milton.P8 Set

theorem BarsOn.fixed_trial {d : ℕ} (hd : 2 ≤ d) {R : Submodule ℝ (V d)}
    {shape : Lattice d → Set (X d) → Prop} (h : BarsOn R shape) (ε : ℝ) (hε : 0 < ε) :
    ∃ c K, FixedTrial R ε c K ∧ shape c.lattice K :=
  fixed_trial_of_joint h (fun i _ hs ht hm hz => bar_joint_all hd i hs ht hm hz) ε hε

theorem BarsAvailable.exterior {d : ℕ} (hd : dimOK d) {R : Submodule ℝ (V d)}
    (h : BarsAvailable R) : ExteriorAvailable .void R := by
  intro ε hε
  have hd' : 2 ≤ d := by rcases hd with rfl|rfl <;> decide
  obtain ⟨c,K,hc,_⟩ := h.on_any.fixed_trial hd' ε hε
  exact ⟨c,K,hc.exterior hd⟩

end Milton.P9
