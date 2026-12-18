import Milton.P8.Template

/-! In the closure over limiting fraction one, the nearby inserts need
only adjust energies. No actual full-volume cell is assumed. -/
noncomputable section
namespace Milton.P8.Tune
open Milton.Elastic MeasureTheory Set Filter Topology

variable {d n : ℕ} {D A B : Tensor d} {b : Fin n → V d} {t δ : ℝ}

abbrev EnergyIndex (n : ℕ) := {a : Fin n × Fin n // a.1 ≤ a.2}

def EnergySource (D : Tensor d) : Prop :=
  ∀ A : Tensor d, pd A → pd (D - A) →
    ∀ (r : ℕ) (F H : Fin r → V d) (ε : ℝ), 0 < ε →
      ∃ U, Cubical U ∧ Insert .void D 1 F H (fun i => quad A (F i))
        (fun i => quad A.inverse (H i)) ε U

private theorem energy_eventually (ha : pd A) (hgap : pd (D - A))
    (hD : pd D) (hB : selfAdj B) (b : Fin n → V d) (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, pd (A + t • B) ∧ pd (D - (A + t • B)) ∧
      ∀ i, quad (A + t • B).inverse (A (load b i)) ≤
        quad A (load b i) - t * quad B (load b i) + t * δ := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hA : Tendsto (fun t : ℝ => A + t • B) (𝓝[>] 0) (𝓝 A) := by
    have hz : A + (0 : ℝ) • B = A := by
      rw [show (0:ℝ) • B = 0 from zero_smul ℝ B,add_zero]
    simpa only [hz] using (ht.smul (tendsto_const_nhds (x := B))).const_add A
  have hadj (t : ℝ) := selfAdj_add ha.1 (selfAdj_smul t hB)
  have hu := eventually_pd ha hA hadj
  have hv := eventually_pd hgap (hA.const_sub D) (fun t => selfAdj_sub hD.1 (hadj t))
  have hc : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i,
      t * quad (A + t • B).inverse (B (load b i)) < δ := by
    apply eventually_all.mpr
    intro i
    have he := ht.mul (((continuous_quad (B (load b i))).tendsto A.inverse).comp
      (tendsto_inverse ha hA))
    exact he.eventually_lt_const (by simpa using hδ)
  filter_upwards [hu,hv,hc,self_mem_nhdsWithin] with t ht' hv' he ht0
  refine ⟨ht',hv',fun i => ?_⟩
  rw [inverse_perturb ht']
  exact add_le_add_right (by rw [sq,mul_assoc]; exact
    (mul_lt_mul_of_pos_left (he i) (show 0 < t from ht0)).le) _

theorem energy_templates (hs : EnergySource D) (hb : Orthonormal ℝ b)
    (hD : pd D) (ha : pd A) (hgap : pd (D - A)) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ ∃ U : EnergyIndex n → Bool → Set (X d),
      ∀ j a, Template .void D b 1 A t δ (some j) a (U j a) := by
  let B (j : EnergyIndex n) (a : Bool) := sign a • perturb b (some j)
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j a, pd (A + t • B j a) ∧
      pd (D - (A + t • B j a)) ∧ ∀ i, quad (A + t • B j a).inverse (A (load b i)) ≤
        quad A (load b i) - t * quad (B j a) (load b i) + t * δ :=
    eventually_all.mpr fun j => eventually_all.mpr fun a =>
      energy_eventually ha hgap hD (selfAdj_smul _ (adj_perturb b (some j))) b hδ
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,ht'⟩ := (hp.and he).exists
  have hv (j : EnergyIndex n) (a : Bool) :
      ∃ U, Template .void D b 1 A t δ (some j) a U := by
    obtain ⟨h1,h2,h3⟩ := ht' j a
    apply template_of_insert hb ht hδ (some j) a _ h3
    intro r F H
    simpa only [volumeWeight,mul_zero,add_zero] using hs _ h1 h2 r F H _ (mul_pos ht hδ)
  choose U hU using hv
  exact ⟨t,ht,U,hU⟩

end Milton.P8.Tune
