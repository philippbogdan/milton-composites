import Milton.P8.ExactGeometry
import Milton.P8.Realize
import Milton.P8.Convergence

/-! Prescribe the period and keep the original cubical filling.
Specializing the tuning proof of Tune.match_family to a full exterior
leaves every geometric property of the positive case visible. -/

noncomputable section
namespace Milton.P8.Tune
open Milton.Elastic Set
open scoped InnerProductSpace
variable {d n : ℕ} {p : Phase} {D A : Tensor d} {f : ℝ}

theorem exact_positive_family (hd : dimOK d) (hD : pd D) (ha : pd A)
    (hf : 0 < f) (hf1 : f < 1) (hs : strictBound p D f A)
    (hsrc : Source p D) (hmove : Moving p D) (L : Lattice d)
    (b : OrthonormalBasis (Fin n) ℝ (V d)) :
    ∃ c : Cell d, c.lattice = L ∧ insertGeometry c ∧ c.frac = f ∧ response c p D A := by
  let δ := 1 / (16 * (Fintype.card (Gauge n) : ℝ))
  have hδ : 0 < δ := by
    have hr : 0 < Fintype.card (Gauge n) := Fintype.card_pos
    unfold δ
    positivity
  obtain ⟨t,ht,U,hu⟩ := templates_exist hsrc b.orthonormal ha hs hf hf1 hδ
  obtain ⟨ρ,hρ⟩ := budget_exists D (load b) (A ∘ load b) (mul_pos ht hδ)
  have hp := hρ.positive
  have hmin : 0 < min (ρ/8) (1/16) := lt_min (by positivity) (by norm_num)
  let c := fullCell L
  have hK := full_exterior p L hmin.le
  obtain ⟨N,⟨r⟩⟩ := pack_layout (Gauge n) hd L (openPeriod L)
    hK.openK hK.inside hp hK.large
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
      (r.large x).le (r.disjoint x) (r.inside x) i Submodule.mem_top
  obtain ⟨x,hx⟩ := match_measurements ht (show δ = _ from rfl) hread he r.neg r.pos
  obtain ⟨hf',he'⟩ := agree_on_family (hW x).1 ha.1 (b := b)
    (f := (C x).frac) (g := f) (fun i => sub_eq_zero.mp (hx i))
  have hw' : W x = A := entries_injective b (by funext i j; exact he' i j)
  exact ⟨C x,(hC x).lattice,full_filling_geometry (r.disjoint x) hV (hC x),hf',hw' ▸ hW x⟩

theorem exact_positive (hd : dimOK d) (hD : pd D) (ha : pd A)
    (hf : 0 < f) (hf1 : f < 1) (hs : strictBound p D f A)
    (hsrc : Source p D) (hmove : Moving p D) (L : Lattice d) :
    ∃ c : Cell d, c.lattice = L ∧ insertGeometry c ∧ c.frac = f ∧ response c p D A :=
  exact_positive_family hd hD ha hf hf1 hs hsrc hmove L (stdOrthonormalBasis ℝ _)

end Milton.P8.Tune
