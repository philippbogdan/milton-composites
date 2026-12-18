import Milton.P8.Mixing
import Milton.P8.Ideal

/-!
Every ideal sequential upper tensor is realized in the joint closure.
The first child can be the pure extreme phase at zero solid fraction.
The positive solid child suffices for positive jump compression.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set

variable {d : ℕ} {p : Phase} {D A M R : Tensor d} {f : ℝ}

theorem empty_joint (p : Phase) (D : Tensor d) : 0 ∈ joint p D 0 := by
  let L : Lattice d := ContinuousLinearEquiv.refl ℝ _
  apply subset_closure (s := regularPairs p D)
  exact ⟨emptyCell L,by simp [emptyCell],emptyCell_frac _,
    response_empty p D (emptyCell_frac _)⟩

theorem full_joint (p : Phase) (hD : pd D) : D ∈ joint p D 1 := by
  let L : Lattice d := ContinuousLinearEquiv.refl ℝ _
  apply subset_closure (s := regularPairs p D)
  exact ⟨fullCell L,by simp [fullCell],fullCell_frac _,
    response_full p hD (fullCell_frac _)⟩

theorem Layers.joint (hloc : LocalTests) (hd : dimOK d) (hD : pd D) (h : Layers p D f A) :
    A ∈ Milton.P8.joint p D f := by
  induction h with
  | start => exact empty_joint p D
  | @step g A U t n h ht ht1 hn hU hmin ih =>
    have hA := h.psd hD
    have hpos := psd_add_pd (psd_smul (sub_nonneg.mpr ht1.le) hA) (pd_smul ht hD)
    have hp : pd (jumpMatrix (jump p n) A D t) :=
      padded_pd hpos.1 (fun x _ hx => hpos.2 x hx)
    have hm := mix_joint (hloc.at_dim hd) (by unfold dimOK at hd; omega) hD hn ⟨ht.le,ht1.le⟩ ih (full_joint p hD) hp
    rwa [mul_one, mix_ideal hA (pd_psd hD) hp ht ht1 hU hmin] at hm

theorem upper_joint (hloc : LocalTests) (hd : dimOK d) (hD : pd D)
    (hR : root D R) (hm : M ∈ moments p R) (hf : 0 < f) (hf1 : f < 1) :
    upper R f M ∈ joint p D f :=
  (upper_layers hD hR hm hf hf1).joint hloc hd hD

end Milton.P8
