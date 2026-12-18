import Milton.P9.JointBands

/-!
# A finite joint with a prescribed transverse jump

The incoming profile is fixed. In a central interval replace all
transverse factors by the same N-rod pressure. The support is then
confined to the rods throughout the slide. The Airy corrections have a
common supremum bound, while increasing N makes the strain uniformly
small on the whole closed carrier.
-/
noncomputable section
namespace Milton.P9
open Milton.Elastic MeasureTheory Set Joint
open scoped ContDiff

theorem finite_joint {d : ℕ} (hd : 2 ≤ d) (i : Fin d)
    {p : ℝ → ℝ} (hs : ContDiff ℝ ∞ p) (ht : tsupport p ⊆ Ioo (-1:ℝ) 1)
    (hm : (∫ s, p s) = 1) (hz : (∫ s, s*p s) = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (v : X d), v i = 0 → ∀ ε : ℝ, 0 < ε →
      ∃ (J : Set (X d)) (σ : Field d) (u : X d → X d), FiniteJoint i p J σ C ∧
        ContDiff ℝ ∞ u ∧ (∀ x, x i ≤ -3/4 → u x = 0) ∧
        (∀ x, 3/4 ≤ x i → u x = v) ∧
        ∀ x ∈ J, ‖sym (jac u x)‖ ≤ ε := by
  obtain ⟨_,_,hp⟩ := pressure_exists hs ht hm hz
  obtain ⟨K,hK,hp,hrod⟩ := rods hp
  obtain ⟨C,hC,hband⟩ := band_exists i hK (l := -1/2) (r := 1/2) (a := -1/4) (b := 1/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨A,hA,ψ,hψ⟩ := slide_exists (show (-1:ℝ)/4 < 1/4 by norm_num)
  refine ⟨C,hC,fun v hv ε hε => ?_⟩
  let M := d * ‖v‖ * A * ‖dyad i i‖
  obtain ⟨N,hN⟩ := exists_nat_gt (max (d:ℝ) (M/ε))
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hN' : 0 < (N:ℝ) := (zero_lt_two.trans_le hd').trans
    ((le_max_left _ _).trans_lt hN)
  have hsmall : M * (N:ℝ)⁻¹ ≤ ε := by
    rw [← div_eq_mul_inv,div_le_iff₀ hN',mul_comm]
    exact ((div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hN)).le
  obtain ⟨q,g,a,b,hq⟩ := hrod N (by exact_mod_cast hN')
  obtain ⟨σ,hσ⟩ := hband p (fun _ => q) hp (fun _ => hq.pressure)
  let J := carrier i p σ
  have hj : FiniteJoint i p J σ C :=
    ⟨carrier_shape i hp hσ.regular,hσ.regular,hσ.bound,fun _ hx => carrier_off hx⟩
  have hr (x : X d) (hx : x ∈ J) (k : Fin d) (hk : k ≠ i)
      (ht' : x i ∈ Ioo (-1/4:ℝ) (1/4)) :
      |x k - g (x k)| ≤ (N:ℝ)⁻¹ ∧ deriv g (x k) = 0 := by
    obtain ⟨r,hr⟩ := mem_iUnion.mp (hq.cover (carrier_rod hσ.through hx ht' hk))
    exact hq.core r _ (Ioo_subset_Icc_self hr)
  obtain ⟨u,hu,hl,hr',hb⟩ := bundle i (a := fun _ => -1/4) (b := fun _ => 1/4)
    (l := -3/4) (r := 3/4) hA (ψ := fun _ => ψ) (fun _ => hψ)
    (fun _ => by norm_num) (fun _ => by norm_num) hq.smooth v hv J (by positivity) hr
  exact ⟨J,σ,u,hj,hu,hl,hr',fun x hx => (hb x hx).trans hsmall⟩

end Milton.P9
