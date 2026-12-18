import Milton.P9.SweepSupport
import Milton.P9.BarGeometry
import Milton.P9.BarInterior
import Mathlib.Tactic.FieldSimp

/-!
# Agreement with the two straight bars

On each plateau the other beam is identically zero. On the active
beam the bar coordinates cancel the shear in every transverse factor
of the section, including the full normalization of its mass.
-/

noncomputable section
namespace Milton.P9.PressureSweep
open Milton.Elastic Set

variable {d : ℕ} {p u : ℝ → ℝ} {w r t a b : ℝ} {i : Fin d}
  {o m l x z : X d} {D : Taper w}

def segment (i : Fin d) (o m : X d) (hm : m i = 1) (t r : ℝ) (hr : 0 < r) : Bar d :=
  ⟨i,o + t • m,m,hm,r,hr⟩

theorem lower_segment (i : Fin d) (o m : X d) (hm : m i = 1) (w r : ℝ) (hr : 0 < r) :
    lowerBar i o m hm w r hr = segment i o m hm (-(w/2)) r hr := by
  rw [lowerBar,segment,neg_smul,sub_eq_add_neg]

theorem upper_segment (i : Fin d) (o m : X d) (hm : m i = 1) (w r : ℝ) (hr : 0 < r) :
    upperBar i o m hm w r hr = segment i o m hm (w/2) r hr := rfl

theorem point_axis (hm : m i = 1) (hr : 0 < r) (o : X d) (t : ℝ) (z : X d) :
    ((segment i o m hm t r hr).point z - o) i = t + r*z i := by
  simp [Bar.point,Bar.shear,segment,hm]
  ring

theorem point_transverse (hm : m i = 1) (hr : 0 < r) (o : X d) (t : ℝ) (z : X d)
    (j : Fin d) (hj : j ≠ i) :
    let y := (segment i o m hm t r hr).point z - o
    y j - y i * m j = r*z j := by
  dsimp only
  rw [point_axis hm hr]
  simp only [Bar.point,Bar.shear,segment,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,Pi.single_eq_of_ne hj]
  ring

theorem on_axis (hm : m i = 1) (hr : 0 < r) (o : X d) (t : ℝ) (hz : z ∈ barBox d) :
    |((segment i o m hm t r hr).point z - o) i - t| ≤ r := by
  rw [point_axis hm hr,add_sub_cancel_left,abs_mul,abs_of_pos hr]
  exact (mul_le_mul_of_nonneg_left (barBox_iff.mp hz i) hr.le).trans_eq (mul_one _)

theorem beam_axial (hm : m i = 1) (hr : 0 < r) (o : X d) (a t : ℝ) (z : X d)
    (hu : u (((segment i o m hm t r hr).point z - o) i) = 1) :
    beam i p r u ((segment i o m hm t r hr).point z - o) m a =
      (a / r^(d-1)) • (segment i o m hm t r hr).profile p z := by
  have he : density i p r m ((segment i o m hm t r hr).point z - o) =
      ∏ j ∈ Finset.univ.erase i, (1/r) * p (z j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [scaled,point_transverse hm hr o t z j (Finset.mem_erase.mp hj).1,
      mul_div_cancel_left₀ _ hr.ne']
  rw [beam,he,hu,mul_one,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,div_pow,one_pow]
  change _ = (a / r^(d-1)) • ((∏ j ∈ Finset.univ.erase i, p (z j)) •
    sym (fun j k => m j * m k))
  rw [smul_smul]
  congr 1
  ring

theorem interior_of_density (h : Profile p r) (hm : m i = 1) (hr : 0 < r)
    (hx : |(x-o) i - t| < r) (hy : density i p r m (x-o) ≠ 0) :
    x ∈ interior (segment i o m hm t r hr).region := by
  let q := segment i o m hm t r hr
  let z := q.coord x
  have he : q.point z = x := q.point_coord _
  rw [← he]
  apply q.point_interior
  apply interior_barBox_iff.mpr
  intro j
  have hj : |r * z j| < r := by
    by_cases hji : j = i
    · subst j
      have hi : (q.point z - o) i = t + r*z i := point_axis hm hr o t z
      rw [he] at hi
      rwa [hi,add_sub_cancel_left] at hx
    · have ht : (q.point z - o) j - (q.point z - o) i * m j = r*z j :=
        point_transverse hm hr o t z j hji
      rw [he] at ht
      rw [← ht]
      exact density_small h hy j hji
  rw [abs_mul,abs_of_pos hr] at hj
  exact (mul_lt_mul_iff_right₀ hr).mp (by rw [mul_one]; exact hj)

theorem lower_eq (D : Taper w) (hr : r ≤ w/16) (a b : ℝ) (m l : X d)
    (hx : |(x-o) i + w/2| ≤ r) :
    stress i p r D o m l a b x = beam i p r D.down (x-o) m a := by
  simp only [stress,beam,(D.at_lower hr hx).2]
  simp

theorem upper_eq (D : Taper w) (hr : r ≤ w/16) (a b : ℝ) (m l : X d)
    (hx : |(x-o) i - w/2| ≤ r) :
    stress i p r D o m l a b x = beam i p r D.up (x-o) l b := by
  simp only [stress,beam,(D.at_upper hr hx).1]
  simp

theorem lower_axial (D : Taper w) (hr : 0 < r) (hr' : r ≤ w/16)
    (o : X d) (hm : m i = 1) (l : X d) (a b : ℝ) (z : X d) (hz : z ∈ barBox d) :
    stress i p r D o m l a b ((lowerBar i o m hm w r hr).point z) =
      (a / r^(d-1)) • (lowerBar i o m hm w r hr).profile p z := by
  have ht := on_axis hm hr o (-(w/2)) hz
  rw [sub_neg_eq_add] at ht
  rw [lower_segment,lower_eq D hr' a b m l ht]
  exact beam_axial hm hr o a _ z (D.at_lower hr' ht).1

theorem upper_axial (D : Taper w) (hr : 0 < r) (hr' : r ≤ w/16)
    (o m : X d) (hl : l i = 1) (a b : ℝ) (z : X d) (hz : z ∈ barBox d) :
    stress i p r D o m l a b ((upperBar i o l hl w r hr).point z) =
      (b / r^(d-1)) • (upperBar i o l hl w r hr).profile p z := by
  have ht := on_axis hl hr o (w/2) hz
  rw [upper_segment,upper_eq D hr' a b m l ht]
  exact beam_axial hl hr o b _ z (D.at_upper hr' ht).2

theorem lower_strip (h : Profile p r) (hr : 0 < r) (hr' : r ≤ w/16)
    (hm : m i = 1) (x : X d) (hx : |x i - o i + w/2| < r)
    (hy : stress i p r D o m l a b x ≠ 0) :
    x ∈ interior (lowerBar i o m hm w r hr).region := by
  change |(x-o) i + w/2| < r at hx
  rw [lower_eq D hr' a b m l hx.le] at hy
  rw [lower_segment]
  exact interior_of_density h hm hr (by rw [sub_neg_eq_add]; exact hx) (beam_ne hy).1

theorem upper_strip (h : Profile p r) (hr : 0 < r) (hr' : r ≤ w/16)
    (hl : l i = 1) (x : X d) (hx : |x i - o i - w/2| < r)
    (hy : stress i p r D o m l a b x ≠ 0) :
    x ∈ interior (upperBar i o l hl w r hr).region := by
  change |(x-o) i - w/2| < r at hx
  rw [upper_eq D hr' a b m l hx.le] at hy
  exact interior_of_density h hl hr hx (beam_ne hy).1

end Milton.P9.PressureSweep
