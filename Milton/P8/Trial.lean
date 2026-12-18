import Milton.P8.Budget
import Milton.P8.Template
import Milton.P8.TunePack
import Milton.P8.FrameData
import Milton.P8.ExteriorFacts
import Milton.P8.Gluing

/-! Uniform control of the actual readings in a filled cell. All
inequalities refer to the same solid, including both lists of tests.
No regularity of the minimizer for the primal energy is used. -/
noncomputable section
namespace Milton.P8.Tune
open Milton.Elastic MeasureTheory Set Filter

variable {d n : ℕ} {J : Type} [Fintype J] {c c' : Cell d}
  {p : Phase} {D A W : Tensor d} {b : Fin n → V d} {f t δ ρ : ℝ}
  {U : J → Set (X d)} {q : J → Patch c.lattice}
  {g : J → Gauge n} {a : J → Bool}
  {R : Submodule ℝ (V d)} {K : Set (X d)}

theorem trial_upper (hD : pd D) (ha : pd A) (hf : 0 < f)
    (ht : 0 < t) (hδ : 0 < δ)
    (hb : Budget D (load b) (A ∘ load b) ρ (t*δ))
    (hU : ∀ j, Template p D b f A t δ (g j) (a j) (U j))
    (hh : Filling c q U c') (hw : response c' p D W)
    (hs : 1 - ρ ≤ ∑ j, (q j).share) (hs1 : ∑ j, (q j).share ≤ 1) (i : Gauge n) :
    measureAt b c'.frac W i ≤ measureAt b f A i + t * bias q g a i + 3*(t*δ) := by
  choose z hz hc using fun j => (hU j).upper i
  let F := load b i
  obtain ⟨y,hy,he,_⟩ := hh.glue D (A := fun _ => F) (t := z)
    (primal_const c p F) (fun _ => Eventually.of_forall fun _ _ => rfl) hz
  rw [energy_const] at he
  have hu := (hw.2 F).1 ⟨y,hy,he.symm⟩
  have hmain := sum_trials (fun j => (q j).share) (fun j => cubeFrac (U j))
    (fun j => cubeCost (U j) D (z j)) (fun j => if i = g j then sign (a j) else 0)
    (volumeWeight i) (c.frac * quad D F) (quad D F) c.frac (measureAt b f A i) t (2*(t*δ))
    (fun j => (q j).share_pos.le) hc
  rw [← hh.frac] at hmain
  have hT : 0 ≤ measureAt b f A i :=
    add_nonneg (mul_nonneg (weight_nonneg i) hf.le) ((pd_psd ha).2 _)
  apply upper_estimate hb.positive.le (mul_pos ht hδ).le (weight_nonneg i) (weight_le i)
    (frac_le_one c) hs hs1 ((pd_psd hD).2 F) hT (hb.upper i)
  exact (add_le_add_right hu _).trans hmain

theorem trial_lower (hD : pd D) (ha : pd A) (hf : f ≤ 1)
    (ht : 0 < t) (hδ : 0 < δ)
    (hb : Budget D (load b) (A ∘ load b) ρ (t*δ))
    (hex : Exterior p R ρ c K)
    (hU : ∀ j, Template p D b f A t δ (g j) (a j) (U j))
    (hh : Filling c q U c') (hw : response c' p D W)
    (hs : 1 - ρ ≤ ∑ j, (q j).share) (hs1 : ∑ j, (q j).share ≤ 1)
    (hq : ∀ j, (q j).region ⊆ K) (i : Gauge n) (hi : A (load b i) ∈ R) :
    measureAt b f A i + t * bias q g a i - 4*(t*δ) ≤ measureAt b c'.frac W i := by
  let F := load b i
  let H := A F
  obtain ⟨z,hz,hk,hc⟩ := hex.recovery H hi
  have hext := energy_recovery (inverse_pd hD).1 hz hc
  choose u hu hsupp hcost using fun j => (hU j).lower i
  have hconst (j) : ∀ᵐ x ∂c.avg, x ∈ (q j).region → z x = H := by
    filter_upwards [hk] with x hx using fun hx' => hx (hq j hx')
  obtain ⟨y,hy,he,hy0⟩ := hh.glue D.inverse (A := fun _ => H) (t := u) hz.1 hconst hu
  have hyd : dual c' p H y := ⟨hy,hy0 hz.2 hsupp⟩
  have hz' : 2 * quad A F - energy c' D.inverse y ≤ quad W F := dual_bound hD hw hyd F
  have hmain := sum_trials (fun j => (q j).share) (fun j => cubeFrac (U j))
    (fun j => cubeCost (U j) D.inverse (u j)) (fun j => if i = g j then sign (a j) else 0)
    (-volumeWeight i) (energy c D.inverse z) (quad D.inverse H) c.frac
    (complementAt b f A i) (-t) (3*(t*δ)) (fun j => (q j).share_pos.le)
    (fun j => by
      have h := hcost j
      rw [shift] at h
      linarith only [h])
  rw [← hh.frac,← he] at hmain
  exact lower_estimate hb.positive.le (mul_pos ht hδ).le (weight_nonneg i) (weight_le i)
    hf hex.large_frac hs hs1 ((pd_psd (inverse_pd hD)).2 H) ((pd_psd ha).2 F)
    (hb.lower i) hext hz' hmain

theorem trial_accuracy (hD : pd D) (ha : pd A) (hf : 0 < f) (hf1 : f ≤ 1)
    (ht : 0 < t) (hδ : 0 < δ)
    (hb : Budget D (load b) (A ∘ load b) ρ (t*δ))
    (hex : Exterior p R ρ c K)
    (hU : ∀ j, Template p D b f A t δ (g j) (a j) (U j))
    (hh : Filling c q U c') (hw : response c' p D W)
    (hs : 1 - ρ ≤ ∑ j, (q j).share)
    (hdis : Pairwise fun i j => Disjoint (q i).region (q j).region)
    (hq : ∀ j, (q j).region ⊆ K) (i : Gauge n) (hi : A (load b i) ∈ R) :
    |measureAt b c'.frac W i - measureAt b f A i - t * bias q g a i| ≤ 4*(t*δ) := by
  have hs1 := share_sum_le_one q hdis
  have hu := trial_upper hD ha hf ht hδ hb hU hh hw hs hs1 i
  have hl := trial_lower hD ha hf1 ht hδ hb hex hU hh hw hs hs1 hq i hi
  rw [abs_le]
  constructor
  · linarith only [hl]
  · linarith only [hu,mul_pos ht hδ]

end Milton.P8.Tune
