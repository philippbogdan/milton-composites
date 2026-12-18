import Milton.P11.Sector
import Milton.P11.Airy

/-! Bounds on the value and the first two partial derivatives after
rescaling lengths by b. The product estimate keeps the constants
independent of b, including in the transition strips. -/
noncomputable section
namespace Milton.P11.Interior
open Milton.Elastic Filter Set
open scoped ContDiff Topology

structure Jet (b : ℝ) (z : X 2) (f : X 2 → ℝ) (A : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  value : |f z| ≤ A
  first : ∀ i, |b * partialX i f z| ≤ A
  second : ∀ i j, |b * (b * partialX i (partialX j f) z)| ≤ A

namespace Jet
variable {b A B : ℝ} {z : X 2} {f g : X 2 → ℝ}

theorem nonneg (h : Jet b z f A) : 0 ≤ A := (abs_nonneg _).trans h.value

theorem mono (h : Jet b z f A) (hab : A ≤ B) : Jet b z f B :=
  ⟨h.smooth, h.value.trans hab, fun i => (h.first i).trans hab,
    fun i j => (h.second i j).trans hab⟩

theorem const (b : ℝ) (z : X 2) (a : ℝ) : Jet b z (fun _ => a) |a| := by
  refine ⟨contDiff_const, le_rfl, ?_, ?_⟩
  · intro i
    simp [partialX_const]
  · intro i j
    rw [show partialX j (fun _ : X 2 => a) = fun _ => 0 from funext (partialX_const a j)]
    simp [partialX_const]

theorem local_zero (hf : ContDiff ℝ ∞ f) (h : f =ᶠ[𝓝 z] fun _ => 0) (hA : 0 ≤ A) :
    Jet b z f A := by
  have he (i : Fin 2) : partialX i f =ᶠ[𝓝 z] fun _ => 0 := by
    refine (partialX_local h i).trans (Eventually.of_forall ?_)
    exact partialX_const 0 i
  refine ⟨hf, by simpa only [h.eq_of_nhds, abs_zero] using hA, ?_, ?_⟩
  · intro i
    simpa only [(he i).eq_of_nhds, mul_zero, abs_zero] using hA
  · intro i j
    simpa only [partialX_congr (he j) i, partialX_const, mul_zero, abs_zero] using hA

theorem add (hf : Jet b z f A) (hg : Jet b z g B) :
    Jet b z (fun x => f x + g x) (A+B) := by
  refine ⟨hf.smooth.add hg.smooth, (abs_add_le _ _).trans (add_le_add hf.value hg.value), ?_, ?_⟩
  · intro i
    rw [partialX_add hf.smooth hg.smooth, mul_add]
    exact (abs_add_le _ _).trans (add_le_add (hf.first _) (hg.first _))
  · intro i j
    rw [show partialX j (fun x => f x + g x) = fun x => partialX j f x + partialX j g x from
      funext (partialX_add hf.smooth hg.smooth j),
      partialX_add (partialX_contDiff hf.smooth _) (partialX_contDiff hg.smooth _),
      mul_add, mul_add]
    exact (abs_add_le _ _).trans (add_le_add (hf.second _ _) (hg.second _ _))

theorem sub (hf : Jet b z f A) (hg : Jet b z g B) :
    Jet b z (fun x => f x - g x) (A+B) := by
  refine ⟨hf.smooth.sub hg.smooth, (abs_sub _ _).trans (add_le_add hf.value hg.value), ?_, ?_⟩
  · intro i
    rw [partialX_sub hf.smooth hg.smooth, mul_sub]
    exact (abs_sub _ _).trans (add_le_add (hf.first _) (hg.first _))
  · intro i j
    rw [show partialX j (fun x => f x - g x) = fun x => partialX j f x - partialX j g x from
      funext (partialX_sub hf.smooth hg.smooth j),
      partialX_sub (partialX_contDiff hf.smooth _) (partialX_contDiff hg.smooth _),
      mul_sub, mul_sub]
    exact (abs_sub _ _).trans (add_le_add (hf.second _ _) (hg.second _ _))

private theorem prod_le {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) : |x*y| ≤ A*B :=
  (abs_mul _ _).le.trans (mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))

theorem mul (hf : Jet b z f A) (hg : Jet b z g B) :
    Jet b z (fun x => f x * g x) (4*A*B) := by
  have hp := mul_nonneg hf.nonneg hg.nonneg
  refine ⟨hf.smooth.mul hg.smooth, (prod_le hf.value hg.value).trans (by linarith), ?_, ?_⟩
  · intro i
    rw [partialX_mul hf.smooth hg.smooth,
      show b * (f z * partialX i g z + g z * partialX i f z) =
        f z * (b * partialX i g z) + (b * partialX i f z) * g z by ring]
    exact (abs_add_le _ _).trans ((add_le_add (prod_le hf.value (hg.first _))
      (prod_le (hf.first _) hg.value)).trans (by linarith))
  · intro i j
    rw [show partialX j (fun x => f x * g x) =
      fun x => f x * partialX j g x + g x * partialX j f x from
        funext (partialX_mul hf.smooth hg.smooth j),
      partialX_add (hf.smooth.mul (partialX_contDiff hg.smooth j))
        (hg.smooth.mul (partialX_contDiff hf.smooth j)),
      partialX_mul hf.smooth (partialX_contDiff hg.smooth _),
      partialX_mul hg.smooth (partialX_contDiff hf.smooth _)]
    calc
      _ = |(f z * (b * (b * partialX i (partialX j g) z)) +
            (b * partialX i f z) * (b * partialX j g z)) +
          ((b * (b * partialX i (partialX j f) z)) * g z +
            (b * partialX j f z) * (b * partialX i g z))| := by ring_nf
      _ ≤ (A*B + A*B) + (A*B + A*B) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (abs_add_le _ _).trans (add_le_add (prod_le hf.value (hg.second _ _))
            (prod_le (hf.first _) (hg.first _)))
        · exact (abs_add_le _ _).trans (add_le_add (prod_le (hf.second _ _) hg.value)
            (prod_le (hf.first _) (hg.first _)))
      _ = _ := by ring

theorem sum {ι : Type} (s : Finset ι) {v : ι → X 2 → ℝ} (hv : ∀ i, Jet b z (v i) A) :
    Jet b z (fun x => ∑ i ∈ s, v i x) (s.card * A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const b z 0
  | @insert i s hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    simpa only [Finset.sum_insert hi] using (hv i).add ih

end Jet

theorem common_bound {ι : Type} [Finite ι] {P : ι → ℝ → Prop}
    (h : ∀ i, ∃ C : ℝ, P i C) (hm : ∀ i a c, a ≤ c → P i a → P i c) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i, P i C := by
  choose a ha using h
  obtain ⟨C,hC⟩ := (finite_range a).bddAbove
  exact ⟨max 1 C, le_max_left _ _, fun i =>
    hm _ _ _ ((hC (mem_range_self i)).trans (le_max_right _ _)) (ha i)⟩


private theorem bounded_family {ι : Type} [Finite ι] (F : ι → X 2 → ℝ)
    (hF : ∀ i, Continuous (F i)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i, ∀ z ∈ hex, |F i z| ≤ C := by
  let K : Set (X 2) := Icc (fun _ => -2) (fun _ => 2)
  have hK : IsCompact K := isCompact_Icc
  have hk : hex ⊆ K := by
    intro z hz
    have h : ∀ i, |z i| ≤ 2 := by
      intro i
      fin_cases i
      · exact hz.1.trans (by norm_num)
      · have hs : 1 ≤ Real.sqrt 3 := by nlinarith [sqrt3_sq,sqrt3_pos]
        have h' := hz.2
        rw [abs_mul, abs_of_pos sqrt3_pos] at h'
        exact (le_mul_of_one_le_left (abs_nonneg (z 1)) hs).trans (by linarith [abs_nonneg (z 0)])
    exact ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩
  refine common_bound ?_ ?_
  · intro i
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hF i).continuousOn
    exact ⟨C, fun z hz => (Real.norm_eq_abs _).symm.le.trans (hC z (hk hz))⟩
  · exact fun _ _ _ ha h z hz => (h z hz).trans ha

theorem smooth_bound {ι : Type} [Finite ι] (P : ι → X 2 → ℝ)
    (hP : ∀ i, ContDiff ℝ ∞ (P i)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i b, 0 ≤ b → b ≤ 1 → ∀ z ∈ hex, Jet b z (P i) C := by
  obtain ⟨A,hA,ha⟩ := bounded_family P (fun i => (hP i).continuous)
  obtain ⟨B,hB,hb⟩ := bounded_family
    (fun p : ι × Fin 2 => partialX p.2 (P p.1))
    (fun p => (partialX_contDiff (hP _) _).continuous)
  obtain ⟨C,hC,hc⟩ := bounded_family
    (fun p : ι × Fin 2 × Fin 2 => partialX p.2.1 (partialX p.2.2 (P p.1)))
    (fun p => (partialX_contDiff (partialX_contDiff (hP _) _) _).continuous)
  refine ⟨A+B+C, by linarith, fun i b h₀ h₁ z hz =>
    ⟨hP i, (ha i z hz).trans (by linarith), ?_, ?_⟩⟩
  · intro j
    rw [abs_mul, abs_of_nonneg h₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₁).trans ((hb (i,j) z hz).trans (by linarith))
  · intro j k
    rw [abs_mul, abs_mul, abs_of_nonneg h₀]
    exact (mul_le_of_le_one_left (mul_nonneg h₀ (abs_nonneg _)) h₁).trans
      ((mul_le_of_le_one_left (abs_nonneg _) h₁).trans ((hc (i,j,k) z hz).trans (by linarith)))

end Milton.P11.Interior
