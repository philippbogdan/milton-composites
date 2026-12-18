import Milton.P7.DiscreteFourier
import Milton.P7.Weak
import Mathlib.Tactic.Module

/-! The common weak limit of the three second differences is a symmetric
matrix with curl-free columns and zero mean. Its trace and the isotropic
values on a contact set are identified from local eventual equalities. -/

noncomputable section
namespace Milton.P7

open Filter MeasureTheory
open scoped Topology

theorem extract_hessian {h : ℕ → ℝ} {f : ℕ → T → ℝ} {c d : T → ℝ} {s : Set T} {B : ℝ}
    (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0)) (hf : ∀ n, Continuous (f n))
    (hb : ∀ n x, (∀ i, |delta (dir i) (h n) (f n) x| ≤ B) ∧
      |delta (dir 0 + dir 1) (h n) (f n) x| ≤ B)
    (hc : Measurable c) (hd : Measurable d) (hs : MeasurableSet s)
    (htr : ∀ᵐ x : T, ∀ᶠ n in atTop, delta (dir 0) (h n) (f n) x + delta (dir 1) (h n) (f n) x = c x)
    (hiso : ∀ᵐ x : T, x ∈ s → ∀ᶠ n in atTop, isoDiff (f n) (h n) x (d x)) :
    (∫ x : T, c x) = 0 ∧
      ∃ D : Fin 2 → W, IsHess D ∧
        (∀ᵐ x : T, trAt D x = c x) ∧ (∀ᵐ x : T, x ∈ s → isoAt D x (d x)) := by
  let L := Ultrafilter.of (atTop : Filter ℕ)
  have hL : (L : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let X : Plane → ℕ → T → ℂ := fun v n x => (delta v (h n) (f n) x : ℂ)
  let r := dir 0 + dir 1
  have hX (v : Plane) (n : ℕ) : Continuous (X v n) := by
    dsimp [X, delta]
    fun_prop (disch := exact hf _)
  have hXi (i : Fin 2) (n : ℕ) (x : T) : ‖X (dir i) n x‖ ≤ B := by
    simpa [X] using (hb n x).1 i
  have hXr (n : ℕ) (x : T) : ‖X r n x‖ ≤ B := by
    simpa [X, r] using (hb n x).2
  choose A hA using fun i => bounded_weak L (hX (dir i)) (hXi i)
  obtain ⟨G, hG⟩ := bounded_weak L (hX r) hXr
  let R : H := (1/2 : ℂ) • (G - (A 0 + A 1))
  let D : Fin 2 → W := ![![A 0, R], ![R, A 1]]
  have hD : IsHess D := by
    refine ⟨rfl, L, h, f, inferInstance, hh, h0.mono_left hL, hf, ?_, ?_⟩
    · intro i
      have hdiag : D i i = A i := by fin_cases i <;> rfl
      rw [hdiag]
      exact hA i
    · have hdiag : D 0 0 + D 1 1 + (2:ℂ) • D 0 1 = G := by
        change A 0 + A 1 + (2:ℂ) • R = G
        dsimp [R]
        module
      rw [hdiag]
      exact hG
  have htrace : ∀ᵐ x : T, (A 0 + A 1) x = (c x : ℂ) := by
    have ht := (hA 0).add (hA 1) (hX (dir 0)) (hX (dir 1))
    have htb (n : ℕ) (x : T) : ‖X (dir 0) n x + X (dir 1) n x‖ ≤ B + B :=
      (norm_add_le _ _).trans (add_le_add (hXi _ n x) (hXi _ n x))
    have ht' := ht.locate hL (fun n => (hX _ n).add (hX _ n)) htb
      (Complex.continuous_ofReal.measurable.comp hc) MeasurableSet.univ (by
        filter_upwards [htr] with x hx
        intro _
        filter_upwards [hx] with n hn
        exact (Complex.ofReal_add _ _).symm.trans (congrArg Complex.ofReal hn))
    exact ht'.mono fun x hx => hx (Set.mem_univ _)
  have ha (i : Fin 2) : ∀ᵐ x : T, x ∈ s → (A i) x = (d x : ℂ) := by
    apply (hA i).locate hL (hX _) (hXi i) (Complex.continuous_ofReal.measurable.comp hd) hs
    filter_upwards [hiso] with x hx
    intro hxs
    filter_upwards [hx hxs] with n hn
    exact congrArg Complex.ofReal (hn.1 i)
  have hg : ∀ᵐ x : T, x ∈ s → G x = 2 * (d x : ℂ) := by
    apply hG.locate hL (hX _) hXr
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hd)) hs
    filter_upwards [hiso] with x hx
    intro hxs
    filter_upwards [hx hxs] with n hn
    simpa [X, r] using congrArg Complex.ofReal hn.2
  refine ⟨?_, D, hD, ?_, ?_⟩
  · apply Complex.ofReal_eq_zero.mp
    have hcast : (∫ x : T, (c x : ℂ)) = Complex.ofReal (∫ x : T, c x) :=
      integral_ofReal (𝕜 := ℂ) (f := c)
    rw [← hcast, ← integral_congr_ae htrace, ← coeff_zero]
    change coeff 0 (D 0 0 + D 1 1) = 0
    rw [coeff_add, hD.zero, hD.zero, add_zero]
  · filter_upwards [htrace, Lp.coeFn_add (A 0) (A 1)] with x hx he
    exact he.symm.trans hx
  · filter_upwards [ha 0, ha 1, hg, Lp.coeFn_smul (1/2 : ℂ) (G - (A 0 + A 1)),
      Lp.coeFn_sub G (A 0 + A 1), Lp.coeFn_add (A 0) (A 1)] with x ha₀ ha₁ hg' he hf' hk
    intro hxs
    have hR : R x = 0 := by
      dsimp [R]
      rw [he, Pi.smul_apply, hf', Pi.sub_apply, hk, Pi.add_apply, hg' hxs,
        ha₀ hxs, ha₁ hxs, smul_eq_mul]
      ring
    intro i j
    fin_cases i <;> fin_cases j <;> simp [D, ha₀ hxs, ha₁ hxs, hR]

end Milton.P7
