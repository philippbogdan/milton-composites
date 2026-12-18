import Milton.P11.SectorWeights
import Milton.P11.SectorCharge
import Milton.P11.HexLimit

/-!
Interpolation of the three quartics. For distinct pieces i,j the
difference vanishes to second order on the line uₖ = 0 for the remaining
axis k. When i is dominant, the j weight vanishes locally outside
the b-strip about that line. Inside the strip the product estimate
for rescaled derivatives costs only a constant times b².
-/
noncomputable section
namespace Milton.P11
open Milton.Elastic Filter
open scoped ContDiff Topology

namespace Interior

def piece : Axis → X 2 → ℝ := ![sectorA, sectorB (-1), sectorB 1]

theorem piece_smooth (i : Axis) : ContDiff ℝ ∞ (piece i) := by
  fin_cases i <;> simp [piece] <;> first | unfold sectorA | unfold sectorB
  all_goals unfold macroQuad horiz vert; fun_prop

private theorem domA {z : X 2} (h : |vert z| ≤ |horiz z|) : Dominates 0 z := by
  intro i hi
  rcases le_total 0 (horiz z) with hx|hx
  · rw [abs_of_nonneg hx, abs_le] at h
    left
    fin_cases i <;> first | exact (hi rfl).elim | (norm_num [u,ca,da]; constructor <;> linarith)
  · rw [abs_of_nonpos hx, abs_le] at h
    right
    fin_cases i <;> first | exact (hi rfl).elim | (norm_num [u,ca,da]; constructor <;> linarith)

private theorem domB {z : X 2} (h : |horiz z| < |vert z|) (hp : 0 ≤ horiz z * vert z) :
    Dominates 2 z := by
  intro i hi
  have hn := (abs_pos.mp ((abs_nonneg _).trans_lt h)).symm
  rcases lt_or_gt_of_ne hn with hy|hy
  · have hx : 0 ≤ horiz z := nonneg_of_mul_nonneg_left hp hy
    rw [abs_of_nonneg hx, abs_of_pos hy] at h
    right
    fin_cases i <;> first | exact (hi rfl).elim | (norm_num [u,ca,da]; constructor <;> linarith)
  · have hx : horiz z ≤ 0 := nonpos_of_mul_nonneg_left hp hy
    rw [abs_of_nonpos hx, abs_of_neg hy] at h
    left
    fin_cases i <;> first | exact (hi rfl).elim | (norm_num [u,ca,da]; constructor <;> linarith)

private theorem domC {z : X 2} (h : |horiz z| < |vert z|) (hp : horiz z * vert z < 0) :
    Dominates 1 z := by
  intro i hi
  rcases (mul_neg_iff.mp hp) with ⟨hx,hy⟩|⟨hx,hy⟩
  · rw [abs_of_pos hx, abs_of_neg hy] at h
    right
    fin_cases i <;> first | exact (hi rfl).elim | (norm_num [u,ca,da]; constructor <;> linarith)
  · rw [abs_of_neg hx, abs_of_pos hy] at h
    left
    fin_cases i <;> first | exact (hi rfl).elim | (norm_num [u,ca,da]; constructor <;> linarith)

theorem choose_piece (z : X 2) : ∃ i, sector z = piece i ∧ Dominates i z := by
  unfold sector
  split
  · rename_i h
    exact ⟨0,rfl,domA h⟩
  · rename_i h
    split
    · rename_i hp
      exact ⟨2,rfl,domB (lt_of_not_ge h) hp⟩
    · rename_i hp
      exact ⟨1,rfl,domC (lt_of_not_ge h) (lt_of_not_ge hp)⟩

private def quotient (p : Axis × Axis) (z : X 2) :=
  let x := horiz z
  let y := vert z
  let a := (y^2 - 2*x*y + 3*x^2)/4
  let b := (y^2 + 2*x*y + 3*x^2)/4
  let c := -x*y/2
  ![![0,a,b],![-a,0,c],![-b,-c,0]] p.1 p.2

private theorem quotient_smooth (p : Axis × Axis) : ContDiff ℝ ∞ (quotient p) := by
  rcases p with ⟨i,j⟩
  unfold quotient horiz vert
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

private theorem factor (i j : Axis) :
    (fun x => piece j x - piece i x) =
      fun x => u (other i j) x * u (other i j) x * quotient (j,i) x := by
  funext x
  fin_cases i <;> fin_cases j <;>
    norm_num [piece,sectorA,sectorB,other,quotient,u,ca,da] <;> ring

def blend (b : ℝ) (z : X 2) := ∑ i, weight b i z * piece i z

theorem blend_smooth (b : ℝ) : ContDiff ℝ ∞ (blend b) :=
  ContDiff.sum fun i _ => (weight_smooth b i).mul (piece_smooth i)

private theorem exact_difference (b : ℝ) (i : Axis) :
    (fun x => blend b x - piece i x) =
      fun x => ∑ j, weight b j x * (piece j x - piece i x) := by
  funext x
  simp only [blend,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,weight_sum,one_mul]

private theorem difference_estimate :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ b, 0 < b → b ≤ 1 → ∀ z ∈ hex,
      Jet b z (fun x => blend b x - sector z x) (C*b^2) := by
  obtain ⟨K,hK,h⟩ := weight_bound
  obtain ⟨A,hA,hq⟩ := smooth_bound quotient quotient_smooth
  have hk : 0 ≤ K := by linarith
  have ha : 0 ≤ A := by linarith
  refine ⟨1+192*K*A, by linarith [mul_nonneg hk ha], fun b hb h₁ z hz => ?_⟩
  obtain ⟨i,hs,hi⟩ := choose_piece z
  rw [hs, exact_difference]
  have ht (j : Axis) :
      Jet b z (fun x => weight b j x * (piece j x - piece i x)) (64*K*A*b^2) := by
    by_cases hji : i = j
    · subst j
      simpa only [sub_self, mul_zero] using
        (Jet.const b z 0).mono (show |(0:ℝ)| ≤ 64*K*A*b^2 by rw [abs_zero]; positivity)
    by_cases he : b < |u (other i j) z|
    · refine Jet.local_zero ((weight_smooth b j).mul ((piece_smooth j).sub (piece_smooth i))) ?_
        (by positivity)
      filter_upwards [weight_zero hb hi hji he] with x hx
      simp only [hx,zero_mul]
    · have hu := jet_coord b hb.le z (other i j) (le_of_not_gt he)
      have hd := (hu.mul hu).mul (hq (j,i) b hb.le h₁ z hz)
      rw [← factor] at hd
      exact ((h b hb z j).mul hd).mono (by ring_nf; exact le_rfl)
  refine (Jet.sum Finset.univ ht).mono ?_
  norm_num [Axis]
  linarith [sq_nonneg b]

private theorem away {z : X 2} (hr : Regular z) (i : Axis) : u i z ≠ 0 := by
  have hx : horiz z ≠ 0 := hr.2.2.1
  have h : |horiz z| ≠ |vert z| := hr.2.2.2
  fin_cases i
  · simpa [u,ca,da] using hx
  · intro he
    norm_num [u,ca,da] at he
    exact h (congrArg abs (by linarith : horiz z = vert z))
  · intro he
    norm_num [u,ca,da] at he
    apply h
    rw [show horiz z = -vert z by linarith, abs_neg]

private theorem exact_local {z : X 2} (hr : Regular z) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), blend b =ᶠ[𝓝 z] sector z := by
  obtain ⟨i,hs,hi⟩ := choose_piece z
  have hev : ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ j, b < |u (other i j) z| := by
    rw [eventually_all]
    exact fun j => (gt_mem_nhds (abs_pos.mpr (away hr _))).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hev] with b hb he
  have hb' : 0 < b := hb
  have ht : ∀ᶠ x in 𝓝 z, ∀ j, weight b j x * (piece j x - piece i x) = 0 := by
    rw [eventually_all]
    intro j
    by_cases hij : i = j
    · subst j
      simp
    · filter_upwards [weight_zero hb' hi hij (he j)] with x hx
      simp only [hx,zero_mul]
  filter_upwards [ht] with x hx
  rw [hs, ← sub_eq_zero, congrFun (exact_difference b i) x]
  exact Finset.sum_eq_zero fun j _ => hx j

theorem exact_charge {z : X 2} (hr : Regular z) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), charge (airy (fun x => macroQuad 0 x + blend b x) z) = idealCost z := by
  filter_upwards [exact_local hr] with b he
  rw [airy_local (show (fun x => macroQuad 0 x + blend b x) =ᶠ[𝓝 z]
    (fun x => macroQuad 0 x + sector z x) from EventuallyEq.rfl.add he)]
  exact sector_charge z

end Interior

open Interior

theorem sector_smoothing :
    ∃ (C : ℝ) (f : ℝ → X 2 → ℝ), 1 ≤ C ∧
      (∀ b, 0 < b → b ≤ 1/1000 → ContDiff ℝ ∞ (f b)) ∧
      (∀ b, 0 < b → b ≤ 1/1000 → ∀ z ∈ hex, ∀ i j : Fin 2,
        |partialX i (partialX j (f b)) z| ≤ C) ∧
      (∀ b, 0 < b → b ≤ 1/1000 → ∀ z ∈ hex,
        |f b z - sector z z| ≤ C*b^2 ∧
        ∀ i : Fin 2, |partialX i (f b) z - partialX i (sector z) z| ≤ C*b) ∧
      (∀ z ∈ hex, Regular z →
        ∀ᶠ b in 𝓝[>] (0 : ℝ),
          charge (airy (fun x => macroQuad 0 x + f b x) z) = idealCost z) := by
  obtain ⟨A,hA,h⟩ := difference_estimate
  obtain ⟨K,hK,hp⟩ := smooth_bound piece piece_smooth
  refine ⟨A+K, blend, by linarith, fun b _ _ => blend_smooth b, ?_, ?_, fun _ _ hr => exact_charge hr⟩
  · intro b hb h₁ z hz i j
    have he := h b hb (by linarith) z hz
    obtain ⟨k,hs,_⟩ := choose_piece z
    rw [hs] at he
    have he' := he.second i j
    rw [show partialX j (fun x => blend b x - piece k x) =
        fun x => partialX j (blend b) x - partialX j (piece k) x from
          funext (partialX_sub (blend_smooth _) (piece_smooth k) j),
      partialX_sub (partialX_contDiff (blend_smooth _) _) (partialX_contDiff (piece_smooth _) _),
      abs_mul,abs_mul,abs_of_pos hb,← mul_assoc,← sq,mul_comm A] at he'
    have hh := le_of_mul_le_mul_left he' (sq_pos_of_pos hb)
    have hv := (hp k 1 zero_le_one le_rfl z hz).second i j
    simp only [one_mul] at hv
    linarith only [(abs_sub_abs_le_abs_sub _ _).trans hh,hv]
  · intro b hb h₁ z hz
    have he := h b hb (by linarith) z hz
    obtain ⟨k,hs,_⟩ := choose_piece z
    have ha : A ≤ A+K := by linarith
    refine ⟨he.value.trans (mul_le_mul_of_nonneg_right ha (sq_nonneg _)), fun i => ?_⟩
    have he' := he.first i
    have hs' : ContDiff ℝ ∞ (sector z) := hs.symm ▸ piece_smooth k
    rw [partialX_sub (blend_smooth b) hs',abs_mul,abs_of_pos hb,
      show A*b^2 = b*(A*b) by ring] at he'
    exact (le_of_mul_le_mul_left he' hb).trans (mul_le_mul_of_nonneg_right ha hb.le)

end Milton.P11
