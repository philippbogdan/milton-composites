import Milton.Common.SmoothCutoff
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Subdivide (−1,1) into N equal open intervals. In each, the central
half is a rod and its central quarter carries the full unnormalized
pressure. Smoothing and reflecting the pressure gives zero first moment.
The total area of these inner cores is 1/2 at every subdivision. This
keeps the normalized pressure bounded independently of the rod count.
-/
noncomputable section
namespace Milton.Elastic.Frame
open Set MeasureTheory Filter Topology
open scoped ContDiff

namespace RodGrid

variable {N : ℕ}

def center (i : Fin N) : ℝ := (2*(i.val:ℝ) + 1 - N) / N

def cell (i : Fin N) : Set ℝ := Ioo (center i - (N:ℝ)⁻¹) (center i + (N:ℝ)⁻¹)
def left (i : Fin N) : ℝ := center i - (N:ℝ)⁻¹ / 2
def right (i : Fin N) : ℝ := center i + (N:ℝ)⁻¹ / 2
def rod (i : Fin N) : Set ℝ := Ioo (left i) (right i)
def core (i : Fin N) : Set ℝ :=
  Icc (center i - (N:ℝ)⁻¹ / 4) (center i + (N:ℝ)⁻¹ / 4)

private theorem inv_posN (h : 0 < N) : 0 < (N:ℝ)⁻¹ := by positivity

theorem endpoints (h : 0 < N) (i : Fin N) :
    -1 < left i ∧ left i < right i ∧ right i < 1 := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast h
  have hi : (i.val:ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
  have hz : 0 ≤ (i.val : ℝ) := by positivity
  have h₁ : -1 + (N:ℝ)⁻¹ ≤ center i := by
    unfold center
    rw [le_div_iff₀ hp, add_mul, inv_mul_cancel₀ hp.ne']
    linarith
  have h₂ : center i ≤ 1 - (N:ℝ)⁻¹ := by
    unfold center
    rw [div_le_iff₀ hp, sub_mul, inv_mul_cancel₀ hp.ne']
    linarith
  unfold left right
  have := inv_posN h
  constructor
  · linarith
  exact ⟨by linarith, by linarith⟩

theorem rod_in (h : 0 < N) (i : Fin N) : Icc (left i) (right i) ⊆ cell i := by
  have := inv_posN h
  rintro x ⟨hl,hr⟩
  unfold left at hl
  unfold right at hr
  exact ⟨by linarith, by linarith⟩

theorem core_in (h : 0 < N) (i : Fin N) : core i ⊆ rod i := by
  have := inv_posN h
  rintro x ⟨hl,hr⟩
  unfold rod left right
  exact ⟨by linarith, by linarith⟩

theorem cores_separated (h : 0 < N) {i j : Fin N} (hij : i < j) :
    center i + (N:ℝ)⁻¹ ≤ center j - (N:ℝ)⁻¹ := by
  have hp : 0 < (N:ℝ) := by exact_mod_cast h
  have hstep : (i.val:ℝ)+1 ≤ j.val := by
    exact_mod_cast (show i.val+1 ≤ j.val from hij)
  unfold center
  rw [← one_div, ← add_div, ← sub_div, div_le_div_iff_of_pos_right hp]
  linarith

theorem disjoint_cells (h : 0 < N) : Pairwise fun i j : Fin N => Disjoint (cell i) (cell j) := by
  intro i j hij
  refine disjoint_left.mpr ?_
  rintro x ⟨hi,hi'⟩ ⟨hj,hj'⟩
  rcases lt_or_gt_of_ne hij with h'|h'
  · exact (hi'.trans_le (cores_separated h h')).not_ge hj.le
  · exact (hj'.trans_le (cores_separated h h')).not_ge hi.le

theorem core_volume (h : 0 < N) : volume.real (⋃ i : Fin N, core i) = 1/2 := by
  have hi : ∀ i : Fin N, core i ⊆ cell i :=
    fun i => (core_in h i).trans (Ioo_subset_Icc_self.trans (rod_in h i))
  have hc : ∀ i : Fin N, IsCompact (core i) := fun _ => isCompact_Icc
  have hd : Pairwise fun i j : Fin N => Disjoint (core i) (core j) :=
    fun i j hij => (disjoint_cells h hij).mono (hi i) (hi j)
  rw [measureReal_iUnion_fintype hd (fun i => (hc i).measurableSet)
    (fun i => (hc i).measure_lt_top.ne)]
  have he (i : Fin N) : volume.real (core i) = (N:ℝ)⁻¹ / 2 := by
    rw [measureReal_def, core, Real.volume_Icc, ENNReal.toReal_ofReal]
    · ring
    · linarith [inv_posN h]
  simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_div_assoc, mul_inv_cancel₀ (by positivity : (N:ℝ) ≠ 0)]

/-- Reflection maps each rod to another in the same subdivision. -/
theorem symmetric {x : ℝ} (hx : -x ∈ ⋃ i : Fin N, rod i) :
    x ∈ ⋃ i : Fin N, rod i := by
  obtain ⟨i,hl,hr⟩ := mem_iUnion.mp hx
  let j : Fin N := ⟨N-1-i.val, by omega⟩
  have he : (j.val:ℝ) + 1 + i.val = N := by
    exact_mod_cast (show j.val + 1 + i.val = N from by dsimp [j]; omega)
  have hc : center j = -center i := by
    unfold center
    rw [← neg_div]
    congr 1
    linarith
  refine mem_iUnion.mpr ⟨j, ?_⟩
  unfold left at hl
  unfold right at hr
  unfold rod left right
  rw [hc]
  exact ⟨by linarith, by linarith⟩

theorem centers (h : 0 < N) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
      ∀ i : Fin N, ∀ x ∈ Icc (left i) (right i),
        |x - g x| ≤ (N:ℝ)⁻¹ ∧ deriv g x = 0 := by
  choose w hw _ hs _ he using fun i : Fin N =>
    smooth_cutoff isCompact_Icc isOpen_Ioo (rod_in h i)
  let g := fun x => ∑ j, center j * w j x
  refine ⟨g,ContDiff.sum (fun i _ => contDiff_const.mul (hw i)),?_⟩
  intro i x hx
  have hplateau : g =ᶠ[𝓝 x] (fun _ => center i) := by
    have hz : ∀ᶠ y in 𝓝 x, ∀ j, j ≠ i → w j y = 0 := by
      refine eventually_all.mpr fun j => ?_
      by_cases hji : j = i
      · exact Eventually.of_forall fun _ hne => (hne hji).elim
      have ht : x ∉ tsupport (w j) := fun h' =>
        disjoint_left.mp (disjoint_cells h hji) (hs j h') (rod_in h i hx)
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp ht] with y hy
      exact fun _ => hy
    filter_upwards [he i x hx,hz] with y hy hy'
    unfold g
    rw [Finset.sum_eq_single i, hy, mul_one]
    · exact fun j _ hji => by rw [hy' j hji, mul_zero]
    · simp
  rw [hplateau.self_of_nhds, hplateau.deriv_eq, deriv_const]
  obtain ⟨hl,hr⟩ := rod_in h i hx
  exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩, rfl⟩

end RodGrid
open RodGrid

theorem rod_profile :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
    ∃ (p g : ℝ → ℝ) (a b : Fin N → ℝ),
      ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ g ∧
      (∀ x, 0 ≤ p x ∧ p x ≤ C) ∧
      (∫ x, p x) = 1 ∧ (∫ x, x * p x) = 0 ∧
      (∀ i, -1 < a i ∧ a i < b i ∧ b i < 1) ∧
      tsupport p ⊆ ⋃ i, Ioo (a i) (b i) ∧
      ∀ i, ∀ x ∈ Icc (a i) (b i), |x - g x| ≤ (N:ℝ)⁻¹ ∧ deriv g x = 0 := by
  refine ⟨4, by norm_num, ?_⟩
  intro N h
  obtain ⟨g,hg,hgx⟩ := centers h
  let K := ⋃ i : Fin N, core i
  let U := ⋃ i : Fin N, rod i
  have hc : IsCompact K := isCompact_iUnion fun _ => isCompact_Icc
  have ho : IsOpen U := isOpen_iUnion fun _ => isOpen_Ioo
  have hku : K ⊆ U := iUnion_mono (core_in h)
  have hsub : U ⊆ Icc (-1:ℝ) 1 := by
    intro x hx
    obtain ⟨i,hl,hr⟩ := mem_iUnion.mp hx
    obtain ⟨ha,_,hb⟩ := endpoints h i
    exact ⟨(ha.trans hl).le,(hr.trans hb).le⟩
  obtain ⟨ζ,hζ,_,hs,hb,he⟩ := smooth_cutoff hc ho hku
  let f := fun t => ζ t + ζ (-t)
  have hf : ContDiff ℝ ∞ f := hζ.add (hζ.comp contDiff_id.neg)
  have hfU : tsupport f ⊆ U := by
    apply (tsupport_add ζ (fun t => ζ (-t))).trans
    refine union_subset hs ?_
    intro t ht
    apply symmetric
    apply hs
    by_contra hn
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) ht
    exact (continuous_neg.tendsto t).eventually (notMem_tsupport_iff_eventuallyEq.mp hn)
  have hfc : HasCompactSupport f :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hfU.trans hsub)
  have hi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfc
  have hn (x : ℝ) : 0 ≤ f x := add_nonneg (hb x).1 (hb (-x)).1
  have hmass : 1/2 ≤ ∫ x, f x := by
    calc
      (1:ℝ)/2 = ∫ _ in K, (1:ℝ) := by
        rw [setIntegral_const, smul_eq_mul, mul_one]
        exact (core_volume h).symm
      _ ≤ ∫ x in K, f x := by
        refine setIntegral_mono_on (continuous_const.continuousOn.integrableOn_compact hc) hi.integrableOn
          hc.measurableSet ?_
        intro x hx
        unfold f
        rw [(he x hx).self_of_nhds]
        exact le_add_of_nonneg_right (hb (-x)).1
      _ ≤ ∫ x, f x := setIntegral_le_integral hi (Eventually.of_forall hn)
  let m := ∫ x, f x
  have hm : 0 < m := lt_of_lt_of_le (by norm_num) hmass
  let p := fun x => m⁻¹ * f x
  refine ⟨p,g,left,right,contDiff_const.mul hf,hg,?_,?_,?_,endpoints h,
    tsupport_mul_subset_right.trans hfU,hgx⟩
  · intro x
    refine ⟨mul_nonneg (inv_pos.mpr hm).le (hn x),?_⟩
    unfold p
    rw [inv_mul_le_iff₀ hm]
    change 1/2 ≤ m at hmass
    unfold f
    linarith [(hb x).2,(hb (-x)).2]
  · unfold p
    rw [integral_const_mul, inv_mul_cancel₀ hm.ne']
  · have hp (x : ℝ) : p (-x) = p x := by simp [p,f,add_comm]
    let u := fun x => x * p x
    have hs' : (fun x => u (-x)) = fun x => -u x := by
      ext x
      dsimp [u]
      rw [hp,neg_mul]
    have hodd := integral_neg_eq_self u volume
    rw [hs',integral_neg] at hodd
    change (∫ x, u x) = 0
    linarith only [hodd]

end Milton.Elastic.Frame
