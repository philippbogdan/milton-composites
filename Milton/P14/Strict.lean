import Milton.P14.Rectangle
import Milton.Companion.P14.Rectangle

/-!
The strict two-coordinate rectangle yields a strict bound with the same
finite moment for both tests. No lower positivity of the prescribed
response eigenvalues is needed. The physical realization is the strict
conclusion of Theorem81.
-/

noncomputable section
namespace Milton.P14
open Milton.Elastic Milton.Bounds Milton.Bounds.IsotropicPhase Milton.P8
open Milton.Companion.P14 Set

variable {d : ℕ} {κ μ f x y : ℝ}

theorem upper_uniform (hd : d = 2 ∨ d = 3) (p : Phase)
    (hk : 0 < κ) (hm : 0 < μ) (hf : 0 < f) (hf' : f < 1) :
    upper (phaseRoot d p κ μ) f (uniformMoment d p κ μ) =
      law d (maxHydro d κ μ f p) (maxShear d κ μ f p) := by
  have hd' : 2 ≤ d := by omega
  have hd₀ : 0 < d := by omega
  have hd₁ : 0 < (d:ℝ) := Nat.cast_pos.mpr hd₀
  have ha : 0 ≤ responseEigen p (d*κ) := by
    cases p <;> simp only [responseEigen] <;> positivity
  have hb : 0 ≤ responseEigen p (2*μ) := by
    cases p <;> simp only [responseEigen] <;> positivity
  have hx := (momentEigen_pos p hk (bulkShift_pos hd' hm)).le
  have hy := (momentEigen_pos p hm (shearShift_pos d hk hm)).le
  rw [phaseRoot,uniformMoment,hydroShare,devShare_eq hd hk hm,
    upper_law hd₀ ha hb hx hy hf hf']
  cases p with
  | void =>
    rw [void_limit hd₁ hk (bulkShift_pos hd' hm) hf hf',
      void_limit (by norm_num : (0:ℝ) < 2) hm (shearShift_pos d hk hm) hf hf']
    rfl
  | rigid =>
    rw [rigid_limit hd₁ hk (bulkShift_pos hd' hm) hf hf',
      rigid_limit (by norm_num : (0:ℝ) < 2) hm (shearShift_pos d hk hm) hf hf']
    rfl

theorem root_of_material (hd : 0 < d) (p : Phase) (hk : 0 < κ) (hm : 0 < μ)
    {C : Tensor d} (hc : isotropic C κ μ) :
    root (material p C) (phaseRoot d p κ μ) := by
  rw [hc.eq_iso, material_eq_law hd p hk hm]
  exact phaseRoot_root hd p hk hm

theorem test_rectangle (hd : d = 2 ∨ d = 3) (p : Phase)
    (hk : 0 < κ) (hm : 0 < μ) {C : Tensor d} (hc : isotropic C κ μ)
    (hf : 0 < f) (hf' : f < 1) (x y : ℝ) :
    test p (material p C) f (law d x y) ↔
      x ∈ Icc 0 (maxHydro d κ μ f p) ∧ y ∈ Icc 0 (maxShear d κ μ f p) := by
  have hd' : 2 ≤ d := by omega
  have hr := root_of_material (show 0 < d by omega) p hk hm hc
  have ht : isotropic (law d x y) (x/d) (y/2) := iso_isotropic ..
  rw [uniform_test hd p hk hm ht hr,
    block_iff_upper hr.1 (uniform_psd hd p hk hm) ht.1 hf hf',
    upper_uniform hd p hk hm hf hf', law_sub, law_psd_iff hd', law_psd_iff hd',
    sub_nonneg, sub_nonneg, mem_Icc, mem_Icc]
  exact and_and_and_comm

theorem strict_rectangle (hd : d = 2 ∨ d = 3) (p : Phase)
    (hk : 0 < κ) (hm : 0 < μ) {C : Tensor d} (hc : isotropic C κ μ)
    (hf : 0 < f) (hf' : f < 1)
    (hx : x ∈ Ico 0 (maxHydro d κ μ f p)) (hy : y ∈ Ico 0 (maxShear d κ μ f p)) :
    strictBound p (material p C) f (law d x y) := by
  have hd₀ : 0 < d := by omega
  refine ⟨(law_psd_iff (by omega : 2 ≤ d)).mpr ⟨hx.1,hy.1⟩,_,_,
    root_of_material hd₀ p hk hm hc,uniformMoment_mem hd p hk hm,?_⟩
  rw [upper_uniform hd p hk hm hf hf', law_sub]
  exact law_pd hd₀ (sub_pos.mpr hx.2) (sub_pos.mpr hy.2)

theorem rectangle_of_theorem81 (h8 : Milton.P8.Theorem81) : Rectangle := by
  refine ⟨extreme_of_p8 ?_,?_⟩
  · intro d hd κ μ hk hm C hc p
    have hC : pd C := hc.eq_iso.symm ▸ iso_pd d hk hm
    have h := h8 d hd C hC p
    exact ⟨h.1, fun f hf hf' => (h.2 f hf hf').1⟩
  · intro d hd κ μ hk hm C hc p f hf x hx y hy
    have hC : pd C := hc.eq_iso.symm ▸ iso_pd d hk hm
    have h := ((h8 d hd C hC p).2 f hf.1 hf.2).2.2.2.2.2
    obtain ⟨c,he,hr,_⟩ := h _ (strict_rectangle hd p hk hm hc hf.1 hf.2 hx hy)
    exact ⟨c,he,_,hr,iso_isotropic ..⟩

end Milton.P14
