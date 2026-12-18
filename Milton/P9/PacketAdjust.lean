import Milton.P9.ArrayFields
import Milton.P9.PacketSum
import Milton.Common.ConnectedChord

/-!
# Small corrections on connected corridors

The compact sets and their open neighborhoods are chosen before the
loads. A positive tolerance for the resultant densities then ensures
that all corrections have a uniform bound. This tolerance may depend
on the chosen period and the actual shape of the corridors.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic Set MeasureTheory Filter Topology
open scoped ContDiff
variable {d : ℕ} {K V Z : Set (X d)} {b : ℝ}

def Adjusts (K V : Set (X d)) (b : ℝ) : Prop :=
  ∀ f : X d → X d, Packet K b 0 0 f → ∃ τ : Field d, ContDiff ℝ ∞ τ ∧
    tsupport τ ⊆ V ∧ (∀ x, ‖τ x‖ ≤ 1) ∧ ∀ x, divStress τ x = -f x

theorem adjusts_small (ho : IsOpen V) (hc : IsConnected V) (hk : IsCompact K) (hi : K ⊆ V) :
    ∀ᶠ b : ℝ in 𝓝[>] 0, Adjusts K V b := by
  obtain ⟨C,hC,h⟩ := connected_correction ho hc hk hi
  have hsmall : ∀ᶠ b : ℝ in 𝓝[>] 0, b < 1/C :=
    (gt_mem_nhds (by positivity : (0:ℝ) < 1/C) : ∀ᶠ b in 𝓝 0, b < 1/C).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [hsmall,self_mem_nhdsWithin] with b hb hb'
  have hb₀ : 0 < b := hb'
  intro f hf
  have hg : Packet K b 0 0 (fun x => -f x) := by
    simpa using hf.scale (-1)
  have he (i j) : (∫ x, x i * (-f x) j) = (∫ x, x j * (-f x) i) := by
    apply sub_eq_zero.mp
    exact (hg.couple i j).trans (by simp)
  obtain ⟨τ,hτ,_,ht,hd,hs⟩ := h b hb₀.le _ hg.smooth hg.inside hg.bound hg.force he
  refine ⟨τ,hτ,ht,fun x => (hs x).trans ?_,fun x => funext (hd x)⟩
  rw [mul_comm]
  exact ((lt_div_iff₀ hC).mp hb).le

theorem correct_packets {U T : Option (Fin d) → Set (X d)}
    (ha : ∀ i, Adjusts (U i) (T i) b) (ht : ∀ i, T i ⊆ Z)
    (f : Option (Fin d) → X d → X d) (hf : ∀ i, Packet (U i) b 0 0 (f i)) :
    ∃ τ : Field d, ContDiff ℝ ∞ τ ∧ tsupport τ ⊆ Z ∧ (∀ x, ‖τ x‖ ≤ d+1) ∧
      ∀ x, divStress τ x = -(f none x + ∑ i : Fin d, f (some i) x) := by
  choose τ hs hu hb hd using fun i => ha i (f i) (hf i)
  refine ⟨fun x => ∑ i, τ i x,ContDiff.sum (fun i _ => hs i),
    compact_sum_tsupport.trans (iUnion_subset fun i => (hu i).trans (ht i)),?_,?_⟩
  · intro x
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hb i x).trans_eq ?_)
    simp
  · intro x
    rw [divStress_sum hs]
    simp only [hd,Fintype.sum_option,Finset.sum_neg_distrib,neg_add]

end Milton.P9
