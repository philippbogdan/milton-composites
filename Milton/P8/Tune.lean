import Milton.P8.Moving
import Milton.P8.Trial
import Milton.P8.FiniteFill

/-! Simultaneous exact matching of volume and all measured entries.
The exterior may enforce an arbitrary subspace of allowed dual means. -/
noncomputable section
namespace Milton.P8
open Milton.Elastic Set
open scoped InnerProductSpace
variable {d n : ℕ} {p : Phase} {D A : Tensor d} {f : ℝ} {R : Submodule ℝ (V d)}

theorem Exterior.increase {c : Cell d} {K : Set (X d)} {δ ρ : ℝ}
    (he : Exterior p R δ c K) (h : δ ≤ ρ) : Exterior p R ρ c K := by
  refine ⟨he.openK,he.inside,he.solid,?_,he.finite,he.forced,?_⟩
  · exact (sub_le_sub_left h _).trans he.large
  · intro H hH
    obtain ⟨y,hy,hk,hc⟩ := he.recovery H hH
    exact ⟨y,hy,hk,hc.trans (mul_le_mul_of_nonneg_right h (sq_nonneg _))⟩

namespace Tune

variable {b : Fin n → V d}

theorem match_family (hd : dimOK d) (hD : pd D) (ha : pd A)
    (hf : 0 < f) (hf1 : f < 1) (hs : strictBound p D f A)
    (hsrc : Source p D) (hmove : Moving p D) (hex : ExteriorAvailable p R)
    (hb : Orthonormal ℝ b) (hr : ∀ i, A (load b i) ∈ R) :
    ∃ (c : Cell d) (W : Tensor d), c.frac = f ∧ response c p D W ∧
      (p = .void → finiteInterface c) ∧ (∀ F, W F ∈ R) ∧
      ∀ i j, ⟪b i,W (b j)⟫_ℝ = ⟪b i,A (b j)⟫_ℝ := by
  let δ := 1 / (16 * (Fintype.card (Gauge n) : ℝ))
  have hδ : 0 < δ := by
    have hr : 0 < Fintype.card (Gauge n) := Fintype.card_pos
    unfold δ
    positivity
  obtain ⟨t,ht,U,hu⟩ := templates_exist hsrc hb ha hs hf hf1 hδ
  obtain ⟨ρ,hρ⟩ := budget_exists D (load b) (A ∘ load b) (mul_pos ht hδ)
  have hp := hρ.positive
  have hmin : 0 < min (ρ/8) (1/16) := lt_min (by positivity) (by norm_num)
  obtain ⟨c,K,hK⟩ := hex _ hmin
  obtain ⟨N,⟨r⟩⟩ := pack_layout (Gauge n) hd c.lattice K hK.openK hK.inside hp hK.large
  let J := (Gauge n × Fin N) × Bool
  let V (j : J) := U (r.group j) (r.plus j)
  have hV (j : J) : Cubical (V j) := (hu _ _).cubic
  have hi (x j) : (r.q x j).region ⊆ c.solid := (r.inside x j).trans hK.solid
  choose C hC using fun x => fill_cells c (r.q x) (r.disjoint x) (hi x) V
    (fun j => (hV j).subset_openCube)
    (fun j => (hV j).isCompact.measurableSet.nullMeasurableSet)
  choose W hW using fun x => response_exists (C x) p hD
  have hc := continuous_frac r.side hC
  have hw := hmove c r.q V C W r.base r.side hi r.disjoint hV hC hW
  let read (x : Gauge n → ℝ) (i : Gauge n) :=
    measureAt b (C x).frac (W x) i - measureAt b f A i
  have hread : Continuous read :=
    continuous_pi fun i => ((continuous_const.mul hc).add (hw (load b i))).sub continuous_const
  have hex' := hK.increase (show min (ρ/8) (1/16) ≤ ρ from
    (min_le_left _ _).trans (by linarith))
  have he (x i) : |read x i - t * bias (r.q x) r.group r.plus i| ≤ 4*(t*δ) :=
    trial_accuracy hD ha hf hf1.le ht hδ hρ hex'
      (fun j => hu (r.group j) (r.plus j)) (hC x) (hW x)
      (r.large x).le (r.disjoint x) (r.inside x) i (hr i)
  obtain ⟨x,hx⟩ := match_measurements ht (show δ = _ from rfl) hread he r.neg r.pos
  have hr' : ∀ F, W x F ∈ R := hK.range (hC x).lattice
    (by rw [(hC x).solid]; exact sdiff_subset) hD (hW x)
  obtain ⟨hf',he'⟩ := agree_on_family (hW x).1 ha.1 (b := b)
    (f := (C x).frac) (g := f) (fun i => sub_eq_zero.mp (hx i))
  obtain ⟨c₀,hf₀,hw₀,hc₀⟩ := (hC x).finish hd hK.finite hV (hW x)
  exact ⟨c₀,W x,hf₀.trans hf',hw₀,hc₀,hr',he'⟩

end Tune
end Milton.P8
