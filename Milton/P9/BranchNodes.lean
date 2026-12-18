import Milton.P9.NodeArea
import Milton.P9.BranchSlide

/-!
# Uniform building blocks for the fixed joint

Choose N = 2^n. The stress cost stays bounded, the interface costs at most
a constant times N, and the cost of any transverse jump decreases as N⁻².
The same choice of rods and closed material works for every jump.
-/
noncomputable section
namespace Milton.P9.Branch
open Milton.Elastic Milton.P8 Milton.P9.Joint MeasureTheory Set
open scoped ContDiff ENNReal

theorem nodes_available_all {d : ℕ} (hd : 2 ≤ d) (i : Fin d)
    {p : ℝ → ℝ} (hs : ContDiff ℝ ∞ p) (ht : tsupport p ⊆ Ioo (-1:ℝ) 1)
    (hm : (∫ s, p s) = 1) (hz : (∫ s, s*p s) = 0) : Available i p := by
  obtain ⟨_,_,hp⟩ := pressure_exists hs ht hm hz
  obtain ⟨K,hK,hp,hrod⟩ := rods hp
  obtain ⟨D,hD,hstress⟩ := Cell.routing i hK hp
  obtain ⟨F,hF,harea⟩ := Cell.mesh_area d (by omega)
  obtain ⟨A,hA,ψ,hψ⟩ := Cell.slides d
  let S := volume.real (barBox d) * D^2
  let W := volume.real (barBox d) * (d * A * ‖dyad i i‖)^2
  let C := F + S + W
  have hS : 0 ≤ S := mul_nonneg measureReal_nonneg (sq_nonneg _)
  have hW : 0 ≤ W := mul_nonneg measureReal_nonneg (sq_nonneg _)
  have hFC : F ≤ C := by unfold C; linarith
  have hSC : S ≤ C := by unfold C; linarith
  have hWC : W ≤ C := by unfold C; linarith
  refine ⟨C,hF.trans_le hFC,fun n => ?_⟩
  obtain ⟨q,g,u,v,hr⟩ := hrod (2^n) (by positivity)
  obtain ⟨σ,hσ⟩ := hstress q hr.pressure
  obtain ⟨w,hw,hw',hwidth⟩ := Cell.width (carrier_shape i hp hσ.regular)
  refine ⟨Cell.mesh i u v w,σ,Cell.mesh_shape hw',fun _ hx => hx.2.1,
    (harea i n u v w hw.le).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hFC (by positivity))),
    hσ.regular,(Cell.stress_energy hσ).trans hSC,
    fun a _ hx => hσ.transmit ht a hx,
    fun _ hx hn => Cell.mesh_vanish hp hr hσ hwidth hx hn,?_⟩
  intro z hz'
  obtain ⟨f,hf,hl,hu,hb⟩ := Cell.slide_energy i hA hψ hr w z hz'
  exact ⟨f,hf,hl,hu,hb.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hWC (sq_nonneg _)) (by positivity))⟩

theorem nodes_available {d : ℕ} (hd : dimOK d) (i : Fin d)
    {p : ℝ → ℝ} (hs : ContDiff ℝ ∞ p) (ht : tsupport p ⊆ Ioo (-1:ℝ) 1)
    (hm : (∫ s, p s) = 1) (hz : (∫ s, s*p s) = 0) : Available i p :=
  nodes_available_all (by rcases hd with rfl|rfl <;> decide) i hs ht hm hz

end Milton.P9.Branch
