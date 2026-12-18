import Milton.P9.EnergyTemplates
import Milton.P8.Moving
import Milton.P8.Trial
import Milton.Common.Isotropic

/-! Exact matching of all energies without imposing a volume equation.
The target is interior in the cone of positive laws below the solid,
although the source cells have volume fractions converging to one. -/
noncomputable section
namespace Milton.P8.Tune
open Milton.Elastic Set
variable {d n : ℕ} {D A : Tensor d}

private theorem match_energy [Nonempty (EnergyIndex n)]
    (hd : 0 < d) (hD : pd D) (ha : pd A) (hgap : pd (D - A))
    (hs : EnergySource D) (hmove : Moving .void D)
    (b : OrthonormalBasis (Fin n) ℝ (V d)) :
    ∃ c : Cell d, response c .void D A := by
  let δ := 1 / (16 * (Fintype.card (EnergyIndex n) : ℝ))
  have hδ : 0 < δ := by
    have hr : 0 < Fintype.card (EnergyIndex n) := Fintype.card_pos
    unfold δ
    positivity
  obtain ⟨t,ht,U,hu⟩ := energy_templates hs b.orthonormal hD ha hgap hδ
  obtain ⟨ρ,hρ⟩ := budget_exists D (load b) (A ∘ load b) (mul_pos ht hδ)
  have hp := hρ.positive
  let L := standardLattice d
  let c := fullCell L
  let K := openPeriod L
  have hK := full_exterior .void L hp.le
  have hm : 1 - min (ρ/8) (1/16) ≤ (periodMeasure L).real K := by
    rw [show K = openPeriod L from rfl,openPeriod_mass]
    exact sub_le_self _ (le_min (by positivity) (by norm_num))
  obtain ⟨N,⟨r⟩⟩ := pack_layout_pos (EnergyIndex n) hd L K hK.openK hK.inside hp hm
  let J := (EnergyIndex n × Fin N) × Bool
  let V (j : J) := U (r.group j) (r.plus j)
  have hV (j : J) : Cubical (V j) := (hu _ _).cubic
  have hi (x j) : (r.q x j).region ⊆ c.solid := (r.inside x j).trans hK.solid
  choose C hC using fun x => fill_cells c (r.q x) (r.disjoint x) (hi x) V
    (fun j => (hV j).subset_openCube)
    (fun j => (hV j).isCompact.measurableSet.nullMeasurableSet)
  choose W hW using fun x => response_exists (C x) .void hD
  have hw := hmove c r.q V C W r.base r.side hi r.disjoint hV hC hW
  let read (x : EnergyIndex n → ℝ) (i : EnergyIndex n) :=
    quad (W x) (load b (some i)) - quad A (load b (some i))
  have hread : Continuous read :=
    continuous_pi fun i => (hw (load b (some i))).sub continuous_const
  have he (x i) : |read x i - t * bias (r.q x) r.group r.plus i| ≤ 4*(t*δ) := by
    have ht' := trial_accuracy hD ha zero_lt_one le_rfl ht hδ hρ hK
      (fun j => hu (r.group j) (r.plus j)) (hC x) (hW x)
      (r.large x).le (r.disjoint x) (r.inside x) (some i) Submodule.mem_top
    simp [measureAt,volumeWeight,bias,read] at ht' ⊢
    exact ht'
  obtain ⟨x,hx⟩ := match_measurements ht (show δ = _ from rfl) hread he r.neg r.pos
  have hmeas : ∀ i, measureAt b 1 (W x) i = measureAt b 1 A i := by
    intro i
    cases i with
    | none => simp [measureAt,load,quad_at_zero]
    | some i =>
      unfold measureAt
      exact congrArg (_ + ·) (sub_eq_zero.mp (hx i))
  have hWA := (agree b (hW x).1 ha.1 hmeas).2
  exact ⟨C x,hWA ▸ hW x⟩

theorem exact_below (hd : 2 ≤ d) (hD : pd D)
    (hs : EnergySource D) (hmove : Moving .void D)
    (ha : pd A) (hgap : pd (D - A)) : ∃ c : Cell d, response c .void D A := by
  obtain ⟨F,_,hF⟩ := exists_shear hd
  let : Nontrivial (V d) := ⟨F,0,hF⟩
  have hn : 0 < Module.finrank ℝ (V d) := Module.finrank_pos
  let i : Fin (Module.finrank ℝ (V d)) := ⟨0,hn⟩
  let : Nonempty (EnergyIndex (Module.finrank ℝ (V d))) := ⟨⟨(i,i),le_rfl⟩⟩
  exact match_energy (by omega) hD ha hgap hs hmove (stdOrthonormalBasis ℝ (V d))

end Milton.P8.Tune
