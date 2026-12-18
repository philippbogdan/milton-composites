import Milton.P9.Core
import Milton.P9.Block
import Milton.P8.PatchMeasure

/-!
# A large scalar period

The prescribed inner cube is kept intact. A collar of fixed thickness
costs at most its first-order relative width times the dimension.
The number of straight joints grows only like face area.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 Set MeasureTheory
open scoped ENNReal

private def sq (d : ℕ) (a b : ℝ) : Set (X d) := univ.pi fun _ => Ioo a b

private theorem mem_sq {d : ℕ} {x : X d} {a b : ℝ} :
    x ∈ sq d a b ↔ ∀ i, a < x i ∧ x i < b := by simp [sq,Set.mem_pi]

private theorem volume_sq (d : ℕ) {a b : ℝ} (h : a ≤ b) :
    volume.real (sq d a b) = (b-a)^d := by
  rw [measureReal_def,sq,Real.volume_pi_Ioo]
  simp [ENNReal.toReal_ofReal (sub_nonneg.mpr h)]

private theorem period_eq_sq {d : ℕ} (L : Lattice d)
    {M : ℝ} (hm : 0 < M) (hL : ∀ x, L x = M • x) : openPeriod L = sq d 0 M := by
  ext x
  rw [mem_sq]
  constructor
  · rintro ⟨y,hy,rfl⟩ i
    rw [hL,Pi.smul_apply,smul_eq_mul]
    obtain ⟨a,b⟩ := mem_openCube.mp hy i
    exact ⟨mul_pos hm a,mul_lt_of_lt_one_right hm b⟩
  intro h
  refine ⟨fun i => x i/M,mem_openCube.mpr (fun i => ?_),?_⟩
  · exact ⟨div_pos (h i).1 hm,(div_lt_one hm).mpr (h i).2⟩
  funext i
  rw [hL,Pi.smul_apply,smul_eq_mul,mul_div_cancel₀ _ hm.ne']

private theorem lower_pow {u : ℝ} (hu : u ≤ 1) (d : ℕ) :
    1 - d*u ≤ (1-u)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,Nat.cast_succ]
    exact le_trans (by nlinarith [mul_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d) (sq_nonneg u)])
      (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hu))

theorem unit_core_large {d : ℕ} (hd : 2 ≤ d) (δ : ℝ) (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ 1 - δ ≤
      (periodMeasure (ContinuousLinearEquiv.refl ℝ (X d))).real
        (Core (ContinuousLinearEquiv.refl ℝ (X d)) η) := by
  let L := ContinuousLinearEquiv.refl ℝ (X d)
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  let η := min (1/4) (δ/(2*d))
  have he : 0 < η := lt_min (by norm_num) (by positivity)
  have h₁ : η ≤ 1/4 := min_le_left _ _
  have h₂ : η * (2*d) ≤ δ := (le_div_iff₀ (by positivity : 0 < (2:ℝ)*d)).mp
    (show η ≤ δ/(2*d) from min_le_right _ _)
  have hc : Core L η = sq d η (1-η) := by
    ext x
    rw [mem_sq]
    simp [Core,L]
  have hp := period_eq_sq L (by norm_num : (0:ℝ)<1) (by simp [L])
  have hs : Core L η ⊆ openPeriod L := by
    rw [hc,hp]
    intro x hx
    exact mem_sq.mpr fun i => ⟨he.trans (mem_sq.mp hx i).1,
      (mem_sq.mp hx i).2.trans (sub_lt_self _ he)⟩
  refine ⟨η,he,?_⟩
  rw [periodMeasureReal_apply_of_subset hs,hc,hp,volume_sq d (by linarith : η ≤ 1-η),
    volume_sq d zero_le_one,sub_zero,one_pow,div_one,show 1-η-η = 1-2*η by ring]
  exact le_trans (by linarith) (lower_pow (by linarith : 2*η ≤ 1) d)

private theorem core_inside {d M : ℕ} {w : ℝ} (hw : 0 < w)
    {L : Lattice d} (hp : openPeriod L = sq d 0 M) : core d M w ⊆ openPeriod L := by
  rw [hp]
  intro x hx
  refine mem_sq.mpr fun j => ?_
  obtain ⟨ha,hb⟩ := hx j
  constructor <;> linarith

private theorem core_sq (d M : ℕ) (w : ℝ) :
    core d M w = sq d (8*w) (M-8*w) := by
  ext x
  rw [mem_sq]
  rfl

private theorem core_large {d M : ℕ} {w δ : ℝ} (hm : 0 < (M:ℝ)) (hw : 16*w ≤ M)
    {L : Lattice d} (hp : openPeriod L = sq d 0 M)
    (hi : core d M w ⊆ openPeriod L)
    (hδ : d*(16*w) ≤ δ*M) : 1-δ ≤ (periodMeasure L).real (core d M w) := by
  rw [periodMeasureReal_apply_of_subset hi,hp,core_sq,volume_sq d (by linarith : 8*w ≤ M-8*w),
    volume_sq d hm.le,sub_zero,← div_pow]
  have he : ((M:ℝ)-8*w-8*w)/M = 1-16*w/M := by field_simp; ring
  rw [he]
  refine le_trans (sub_le_sub_left ?_ _) (lower_pow ((div_le_one hm).mpr hw) d)
  rw [← mul_div_assoc]
  exact (div_le_iff₀ hm).mpr hδ

private theorem bar_sum {d M A : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hm : 1 ≤ (M:ℝ))
    (h : 2*A ≤ δ*M) (ι : Type) (_ : Fintype ι) (hn : Fintype.card ι ≤ A*(M^(d-1)+1))
    (q : ι → Bar d) (hq : ∀ j, (q j).r ≤ 1) :
    (∑ j, (q j).r ^ d) ≤ δ * (M:ℝ)^d := by
  have hn' : (Fintype.card ι:ℝ) ≤ (A:ℝ)*((M:ℝ)^(d-1)+1) := by exact_mod_cast hn
  calc
    _ ≤ ∑ _j : ι, (1:ℝ) :=
      Finset.sum_le_sum fun j _ => pow_le_one₀ (q j).pos.le (hq j)
    _ = (Fintype.card ι:ℝ) := by simp
    _ ≤ _ := hn'
    _ ≤ 2*A*(M:ℝ)^(d-1) := by
      linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ (n := d-1) hm) (Nat.cast_nonneg A)]
    _ ≤ δ*M*(M:ℝ)^(d-1) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [mul_assoc,← pow_succ',Nat.sub_add_cancel hd]

theorem large_period {d : ℕ} (hd : 3 ≤ d) {w : ℝ} (hw : 0 < w) (hw' : w < 1/64)
    (A : ℕ) (η δ : ℝ) (hη : 0 < η) (hδ : 0 < δ) :
    ∃ (M : ℕ) (L : Lattice d), 4 ≤ M ∧ (∀ x, L x = (M:ℝ) • x) ∧
      IsOpen (core d M w) ∧ core d M w ⊆ openPeriod L ∧ Core L η ⊆ core d M w ∧
      1 - δ ≤ (periodMeasure L).real (core d M w) ∧
      volume.real (openPeriod L) = (M:ℝ)^d ∧
      ∀ (ι : Type) (_ : Fintype ι), Fintype.card ι ≤ A*(M^(d-1)+1) →
        ∀ q : ι → Bar d, (∀ j, (q j).r ≤ 1) →
          (∑ j, (q j).r ^ d) ≤ δ * volume.real (openPeriod L) := by
  obtain ⟨M,hM⟩ := exists_nat_gt (max 4 (max (8*w/η)
    (max (d*(16*w)/δ) ((2:ℝ)*A/δ))))
  have hm₄ := (le_max_left _ _).trans hM.le
  have hm : 0 < (M:ℝ) := by linarith
  have he := (le_max_right _ _).trans hM.le
  have hηM := (div_le_iff₀ hη).mp ((le_max_left _ _).trans he)
  have he' := (le_max_right _ _).trans he
  have hc := (div_le_iff₀ hδ).mp ((le_max_left _ _).trans he')
  have ha := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans he')
  let L : Lattice d :=
    (LinearEquiv.smulOfNeZero ℝ (X d) (M:ℝ) hm.ne').toContinuousLinearEquiv
  have hL (x) : L x = (M:ℝ) • x := rfl
  have hp := period_eq_sq L hm hL
  have hi := core_inside hw hp
  have hv : volume.real (openPeriod L) = (M:ℝ)^d := by
    rw [hp,volume_sq d hm.le,sub_zero]
  refine ⟨M,L,by exact_mod_cast hm₄,hL,?_,hi,?_,
    core_large hm (by linarith) hp hi (by linarith),hv,?_⟩
  · rw [core_sq]
    exact isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  · rintro _ ⟨x,hx,rfl⟩ j
    obtain ⟨h₁,h₂⟩ := hx j
    rw [hL,Pi.smul_apply,smul_eq_mul]
    constructor <;> linarith [mul_lt_mul_of_pos_left h₁ hm,mul_lt_mul_of_pos_left h₂ hm]
  rw [hv]
  exact bar_sum (by omega : 1 ≤ d) (by linarith) (by linarith)

end Milton.P9
