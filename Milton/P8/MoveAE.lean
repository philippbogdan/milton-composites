import Milton.P8.Scale
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Almost everywhere identities pass through affine placements and L²
limits. Only points inside the open period are tested, so wrapping the
period introduces no extra trace condition. -/
noncomputable section
namespace Milton.P8.Transport
open Milton.Elastic MeasureTheory Filter Topology Set
open scoped ENNReal

variable {d : ℕ} {c : Cell d} {p : Phase} {L : Lattice d}

theorem ae_placement (q r : Patch L) {P : X d → Prop}
    (h : ∀ᵐ x ∂periodMeasure L, P x) :
    ∀ᵐ x ∂periodMeasure L, x ∈ r.region → P (q.place (r.coord x)) := by
  let U := {x | x ∈ openCube d ∧ ¬P (q.place x)}
  have hu : U ⊆ openCube d := fun _ hx => hx.1
  have hu0 : periodMeasure L (q.place '' U) = 0 := by
    apply measure_mono_null _ (ae_iff.mp h)
    rintro _ ⟨x,hx,rfl⟩
    exact hx.2
  rw [periodMeasure_apply_of_subset ((image_mono hu).trans q.region_subset),
    q.volume_place,div_eq_mul_inv] at hu0
  have hv := (mul_eq_zero.mp hu0).resolve_right
    (ENNReal.inv_ne_zero.mpr (volume_openPeriod_ne_top L))
  have hn := (mul_eq_zero.mp hv).resolve_left
    (ENNReal.ofReal_pos.mpr (pow_pos q.side_pos d)).ne'
  rw [ae_iff]
  apply measure_mono_null _ (r.coord_quasi.preimage_null hn)
  intro x hx
  exact ⟨r.mem_region.mp (by_contra fun hy => hx (fun he => (hy he).elim)),
    fun he => hx (fun _ => he)⟩

theorem ae_subseq {u : ℕ → Full c} {v : Full c}
    (h : Tendsto u atTop (𝓝 v)) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ᵐ x ∂c.avg,
      Tendsto (fun k => u (m k) x) atTop (𝓝 (v x)) := by
  exact (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae

theorem residual_ae {z : ℕ → Field d} (hz : ∀ n, primal c p 0 (z n))
    (ht : Tendsto (fun n => asLp (hz n)) atTop (𝓝 0)) :
    ∃ m : ℕ → ℕ, StrictMono m ∧ ∀ᵐ x ∂c.avg,
      Tendsto (fun k => z (m k) x) atTop (𝓝 0) := by
  obtain ⟨m,hm,ha⟩ := ae_subseq ht
  refine ⟨m,hm,?_⟩
  have he : ∀ᵐ x ∂c.avg, ∀ n, asLp (hz n) x = z n x :=
    ae_all_iff.mpr fun n => asLp_ae _
  filter_upwards [ha,he,Lp.coeFn_zero (V d) 2 c.avg] with x hx he' h0
  simpa only [h0,he',Pi.zero_apply] using hx

theorem partial_ae {g : ℕ → Field d} (h : ∀ n, Piece c p (g n))
    (r : Patch c.lattice) :
    ∀ᵐ x ∂c.avg, ∀ n, (∑ k ∈ Finset.range n, (h k).atPatch r) x =
      ∑ k ∈ Finset.range n, g k (r.coord x) := by
  apply ae_all_iff.mpr
  intro n
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    filter_upwards [ih,(h n).ae_atPatch r,ae_mem_openPeriod c.lattice,
      Lp.coeFn_add (∑ k ∈ Finset.range n, (h k).atPatch r) ((h n).atPatch r)]
      with x hi hv hx ha
    rw [ha,Pi.add_apply,hi,hv,Patch.liftField,wrap_eq_self hx]

/-- The limit can be specified by its values on the moving compact core
and by its vanishing on the exterior of the current patch. -/
structure Matches (c : Cell d) (p : Phase) (q r : Patch c.lattice)
    (K : Set (X d)) (z : Field d) (u : Full c) : Prop where
  compatible : Rep c p 0 u
  outside : ∀ᵐ x ∂c.avg, x ∉ r.region → u x = 0
  core : ∀ᵐ x ∂c.avg, r.coord x ∈ K → u x = z (q.place (r.coord x))

theorem series_matches {q r : Patch c.lattice} {K : Set (X d)} (hi : K ⊆ openCube d)
    {a g : ℕ → Field d} {v : Full c} (ha : ∀ n, primal c p 0 (a n))
    (hg : ∀ n, Piece c p (g n))
    (ht : Tendsto (fun n => asLp (ha n)) atTop (𝓝 0))
    (he : ∀ n x, x ∈ K → g n x = a n (q.place x) - a (n+1) (q.place x))
    (hv : Tendsto (fun n => ∑ k ∈ Finset.range n, (hg k).atPatch r) atTop (𝓝 v)) :
    Matches c p q r K (a 0) v := by
  obtain ⟨m,hm,hm'⟩ := residual_ae ha ht
  obtain ⟨n,hn,hn'⟩ := ae_subseq (hv.comp hm.tendsto_atTop)
  refine ⟨rep_limit (fun i => rep_sum (Finset.range i) _ (fun k =>
    ⟨_,(hg k).admissible r,(hg k).ae_atPatch r⟩)) hv,?_,?_⟩
  · filter_upwards [hn',partial_ae hg r] with x hx hx' ho
    apply tendsto_nhds_unique hx
    apply tendsto_const_nhds.congr'
    filter_upwards with t
    rw [Function.comp_apply,hx']
    exact (Finset.sum_eq_zero fun k _ => r.correction_zero (hg k).support ho).symm
  · filter_upwards [hn',partial_ae hg r,ae_placement q r hm'] with x hx hx' hx'' hk
    have h₀ := (hx'' (r.mem_region.mpr (hi hk))).comp hn.tendsto_atTop
    have h₁ := (tendsto_const_nhds (x := a 0 (q.place (r.coord x)))).sub h₀
    rw [sub_zero] at h₁
    apply tendsto_nhds_unique hx
    apply h₁.congr'
    filter_upwards with t
    simp only [Function.comp_apply,hx',he _ _ hk]
    exact (sum_cancel (fun i => a i (q.place (r.coord x))) (m (n t))).symm

end Milton.P8.Transport
