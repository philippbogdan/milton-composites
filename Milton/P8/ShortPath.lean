import Milton.P8.Mixing
import Milton.P8.JumpAt
import Milton.P8.RankOne
import Milton.Targets.P8

/-!
Interpolate between a positive tensor and its short. A normal excluding
the released vector makes the jump compression positive through the
entire path. Its values stay between the endpoints in quadratic order.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic Set Filter Topology

variable {d : ℕ} {p : Phase} {D A T : Tensor d} {e : V d} {f t : ℝ}

/-- The part of the release lemma used by the layer path. -/
def ShortJoint (p : Phase) (D : Tensor d) : Prop :=
  ∀ {f : ℝ} {A : Tensor d}, pd A → A ∈ joint p D f →
    ∀ {e : V d}, ‖e‖ = 1 → short A e ∈ joint p D f

theorem shortJoint_of_lemma87 (h : Lemma87) (hd : dimOK d) (p : Phase) (hD : pd D) :
    ShortJoint p D := by
  have hm : material p (material p D) = D := by
    cases p
    · rfl
    · exact inverse_inverse hD
  intro f A ha hA e he
  have hl : pd A → A ∈ joint p (material p (material p D)) f →
      ∀ u : V d, ‖u‖ = 1 → short A u ∈ joint p (material p (material p D)) f :=
    h d hd _ (material_pd p hD) p f A
  rw [hm] at hl
  exact hl ha hA e he

theorem short_jumpMatrix_pd (ha : pd A) (he : e ≠ 0)
    {K : Submodule ℝ (V d)} (hk : e ∉ K) (ht : 0 ≤ t) :
    pd (jumpMatrix K (short A e) A t) := by
  have hs := short_psd ha he
  apply padded_pd (selfAdj_add (selfAdj_smul _ hs.1) (selfAdj_smul _ ha.1))
  intro x hx hx'
  have hp : 0 < quad (short A e) x := by
    refine (hs.2 x).lt_of_ne ?_
    intro h
    obtain ⟨a,heq⟩ := (short_kernel_iff ha he x).mp ((quad_eq_zero_iff hs x).mp h.symm)
    have hne : a ≠ 0 := by
      intro hz
      apply hx'
      rw [heq,hz,zero_smul]
    apply hk
    have hmem := K.smul_mem a⁻¹ hx
    rwa [heq,inv_smul_smul₀ hne] at hmem
  have hl := (short_le ha he).2 x
  rw [quad_sub] at hl
  rw [quad_add,quad_smul,quad_smul]
  linarith only [hp, mul_nonneg ht hl]

theorem segment_joint_at (hloc : LocalTestsAt d) (hd : 2 ≤ d) (hD : pd D)
    (ha : pd A) (hA : A ∈ joint p D f) (he : e ≠ 0)
    (hs : short A e ∈ joint p D f) (b : ℝ) (hb : b ∈ Icc (0:ℝ) 1) :
    (1-b) • A + b • short A e ∈ joint p D f := by
  obtain ⟨n,hn,hk⟩ := exists_not_mem_jump_at hd p he
  let K := jump p n
  let U := fun t => mix K (short A e) A t
  have hp (t) (ht : t ∈ Icc (0:ℝ) 1) : pd (jumpMatrix K (short A e) A t) :=
    short_jumpMatrix_pd ha he hk ht.1
  have hc : ContinuousOn U (Icc 0 1) := by
    intro t ht
    exact (tendsto_mix (hp t ht) tendsto_const_nhds tendsto_const_nhds
      (show Tendsto (fun u : ℝ => u) (𝓝 t) (𝓝 t) from tendsto_id)).mono_left nhdsWithin_le_nhds
  have hu (t) (ht : t ∈ Icc (0:ℝ) 1) : U t ∈ joint p D f :=
    mix_joint_same hloc hd hD hn ht hs hA (hp t ht)
  have hord (t) (ht : t ∈ Icc (0:ℝ) 1) :
      psd (U t - short A e) ∧ psd (A - U t) :=
    mix_order (short_psd ha he) (pd_psd ha) (short_le ha he) (hp t ht) ht
  exact short_segment_mem ha he hc (mix_zero _ _ _) (mix_one _ _ _) hu
    (fun t ht => (hord t ht).1) (fun t ht => (hord t ht).2) b hb

theorem joint_of_psd_sub_at (hloc : LocalTestsAt d)
    (hrel : ∀ {A : Tensor d}, pd A → A ∈ joint p D f →
      ∀ {e : V d}, ‖e‖ = 1 → short A e ∈ joint p D f)
    (hd : 2 ≤ d) (hD : pd D) (ha : pd A) (hA : A ∈ joint p D f)
    (ht : pd T) (hle : psd (A-T)) : T ∈ joint p D f := by
  refine mem_of_psd_sub ?_ hA ha ht hle
  intro B hB hb e he b h
  have he' : e ≠ 0 := fun hz => by simp [hz] at he
  exact segment_joint_at hloc hd hD hb hB he' (hrel hb hB he) b h

theorem joint_of_psd_sub (hloc : LocalTests) (hrel : ShortJoint p D)
    (hd : dimOK d) (hD : pd D) (ha : pd A) (hA : A ∈ joint p D f)
    (ht : pd T) (hle : psd (A-T)) : T ∈ joint p D f :=
  joint_of_psd_sub_at (hloc.at_dim hd) (fun {_} hb hB {_} he => hrel hb hB he)
    (by unfold dimOK at hd; omega) hD ha hA ht hle

end Milton.P8
