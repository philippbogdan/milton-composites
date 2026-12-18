import Milton.Common.DoubleCurl

/-!
# Localizing a smooth periodic equilibrium stress

Multiply the potential by a fixed cutoff. On the region where the
cutoff is locally one its double curl agrees with the old stress.
The product rule exposes only contracted derivatives of the potential,
so the error is bounded using first and second primitives only.
-/

noncomputable section
namespace Milton.Elastic.StressPotential
open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {L : Lattice d} {A : Field d}
  {ζ : Scalar d} {U : Four d}

def cut (ζ : Scalar d) (U : Four d) : Four d :=
  fun i k j l x => ζ x * U i k j l x

theorem cut_potential (h : Potential U) (hζ : ContDiff ℝ ∞ ζ) :
    Potential (cut ζ U) where
  smooth i k j l := hζ.mul (h.smooth i k j l)
  swap i k j l := by unfold cut; rw [h.swap i k j l]
  skew i k j l := by
    funext x
    unfold cut
    rw [h.skew i k j l, mul_neg]

theorem cut_support (ζ : Scalar d) (U : Four d) (i k j l : Fin d) :
    tsupport (cut ζ U i k j l) ⊆ tsupport ζ :=
  tsupport_mul_subset_left

def localized (L : Lattice d) (ζ : Scalar d) (A : Field d) : Field d :=
  curl (cut ζ (second L A))

theorem localized_support (L : Lattice d) (ζ : Scalar d) (A : Field d) :
    tsupport (localized L ζ A) ⊆ tsupport ζ :=
  curl_support (isClosed_tsupport _) (cut_support ζ (second L A))

theorem localized_compact (L : Lattice d) (hc : HasCompactSupport ζ) (A : Field d) :
    HasCompactSupport (localized L ζ A) :=
  IsCompact.of_isClosed_subset hc (isClosed_tsupport _) (localized_support L ζ A)

variable (h : SmoothEquilibrium L A)
include h

theorem second_potential : Potential (second L A) :=
  ⟨second_smooth h, second_swap h, second_skew⟩

theorem recover (i j : Fin d) (x : X d) :
    curlEntry (second L A) i j x = entryFn A i j x := by
  unfold curlEntry twice
  rw [← first_contract h i j x]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← partialX_sum Finset.univ
    (u := fun l => partialX l (second L A i k j l))
    (fun l _ => partialX_contDiff (second_smooth h i k j l) l)]
  simp_rw [second_contract h i k j]

variable (hζ : ContDiff ℝ ∞ ζ)
include hζ

theorem localized_smooth : ContDiff ℝ ∞ (localized L ζ A) :=
  curl_smooth (cut_potential (second_potential h) hζ)

theorem localized_mean (hc : HasCompactSupport ζ) :
    (∫ x, localized L ζ A x) = 0 :=
  curl_mean (cut_potential (second_potential h) hζ) hc (cut_support _ _)

theorem localized_div (x : X d) (i : Fin d) :
    ∑ j, partialX j (entryFn (localized L ζ A) i j) x = 0 :=
  curl_div (cut_potential (second_potential h) hζ) x i

theorem localized_eq {x : X d} (h₁ : ζ =ᶠ[𝓝 x] (fun _ => 1)) :
    localized L ζ A x = A x := by
  ext ⟨i,j⟩
  change entryFn (curl (cut ζ (second L A))) i j x = entryFn A i j x
  rw [curl_entry (cut_potential (second_potential h) hζ), ← recover h i j x]
  unfold curlEntry twice
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  apply partialX_congr
  obtain ⟨s,hs,ho,hx⟩ := mem_nhds_iff.mp (show {z | ζ z = 1} ∈ 𝓝 x from h₁)
  filter_upwards [ho.mem_nhds hx] with y hy
  apply partialX_congr
  filter_upwards [ho.mem_nhds hy] with z hz
  simp [cut, show ζ z = 1 from hs hz]

omit h in
theorem partialX_mul_twice {g : Scalar d} (hg : ContDiff ℝ ∞ g)
    (k l : Fin d) (x : X d) :
    partialX k (partialX l (fun z => ζ z * g z)) x =
      ζ x * partialX k (partialX l g) x +
      partialX k ζ x * partialX l g x +
      partialX l ζ x * partialX k g x +
      partialX k (partialX l ζ) x * g x := by
  rw [show partialX l (fun z => ζ z * g z) =
      (fun z => ζ z * partialX l g z + g z * partialX l ζ z) from
    funext (partialX_mul hζ hg l)]
  rw [partialX_add (hζ.mul (partialX_contDiff hg l)) (hg.mul (partialX_contDiff hζ l)),
    partialX_mul hζ (partialX_contDiff hg l), partialX_mul hg (partialX_contDiff hζ l)]
  ring

/-- The correction terms have one or two derivatives on the cutoff.
The remaining factors are the first and second primitives. -/
theorem localized_entry (i j : Fin d) (x : X d) :
    entryFn (localized L ζ A) i j x =
      ζ x * entryFn A i j x +
      (∑ k, partialX k ζ x * first L A i k j x) +
      (∑ l, partialX l ζ x * first L A j l i x) +
      (∑ k, ∑ l, partialX k (partialX l ζ) x * second L A i k j l x) := by
  unfold localized
  rw [curl_entry (cut_potential (second_potential h) hζ)]
  have hr : (∑ k, ∑ l, partialX k ζ x * partialX l (second L A i k j l) x) =
      ∑ k, partialX k ζ x * first L A i k j x := by
    simp only [← Finset.mul_sum, second_contract h]
  have hl : (∑ k, ∑ l, partialX l ζ x * partialX k (second L A i k j l) x) =
      ∑ l, partialX l ζ x * first L A j l i x := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, second_contract_left h]
  have h0 : (∑ k, ∑ l, ζ x * partialX k (partialX l (second L A i k j l)) x) =
      ζ x * entryFn A i j x := by
    simp only [← Finset.mul_sum]
    exact congrArg (ζ x * ·) (recover h i j x)
  unfold curlEntry twice cut
  simp only [partialX_mul_twice hζ (second_smooth h _ _ _ _),
    Finset.sum_add_distrib, hr, hl, h0]

end Milton.Elastic.StressPotential
