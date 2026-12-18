import Milton.P8.Moving
import Milton.P8.Correction
import Milton.P8.MovingUpper

/-! The moving dual recovery is exact on every nearby solid. Since its
cost is continuous in L² and optimal at the reference parameter, it
proves lower semicontinuity of the actual response. -/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set Filter Topology
variable {d : ℕ} {p : Phase} {D : Tensor d}

theorem moving_lower (hD : pd D) {α : Type} [MetricSpace α] {J : Type} [Fintype J]
    (c : Cell d) (q : α → J → Patch c.lattice) (U : J → Set (X d))
    (C : α → Cell d) (W : α → Tensor d)
    (hb : ∀ j, Continuous (fun x => (q x j).base))
    (hs : ∀ j, Continuous (fun x => (q x j).side))
    (hi : ∀ x j, (q x j).region ⊆ c.solid)
    (hd : ∀ x, Pairwise fun i j => Disjoint (q x i).region (q x j).region)
    (hu : ∀ j, Cubical (U j)) (hc : ∀ x, Filling c (q x) U (C x))
    (hw : ∀ x, response (C x) p D (W x)) (F : V d) (a : α) (r : ℝ)
    (hr : r < quad (W a) F) :
    ∀ᶠ x in 𝓝 a, r < quad (W x) F := by
  obtain ⟨z,hz,he⟩ := dual_exists hD (hw a) F
  have hz' := primal_of_lattice (hc a).lattice.symm hz.1
  have hav (x) : (C x).avg = c.avg := by simp only [Cell.avg,(hc x).lattice]
  have h0 := hz.2
  rw [hav a] at h0
  obtain ⟨v,hv,hp,ha,hnear⟩ := Transport.transport hz' hb hs hi hd hu hc h0
  have hs' : Transport.cost D.inverse (v a) = quad (W a) F := by
    rw [ha,Transport.cost_eq D.inverse (hc a).lattice (Transport.asLp_ae hz') h0,he]
  have ht : Continuous (fun x => 2 * quad (W a) F - Transport.cost D.inverse (v x)) :=
    continuous_const.sub ((Transport.continuous_cost c D.inverse).comp hv)
  have hr' : r < 2 * quad (W a) F - Transport.cost D.inverse (v a) := by
    rw [hs']
    linarith only [hr]
  filter_upwards [hnear,(ht.tendsto a).eventually_const_lt hr'] with x hzero hbound
  obtain ⟨y,hy,hxy⟩ := hp x
  have hsy : ∀ᵐ t ∂c.avg, t ∉ (C x).solid → y t = 0 := by
    filter_upwards [hzero,hxy] with t ht he' using fun hn => he'.symm.trans (ht hn)
  have hyd : dual (C x) p (W a F) y :=
    ⟨primal_of_lattice (hc x).lattice hy,by rw [hav]; exact hsy⟩
  rw [Transport.cost_eq D.inverse (hc x).lattice hxy hsy] at hbound
  exact hbound.trans_le (dual_bound hD (hw x) hyd F)

theorem moving (p : Phase) (hD : pd D) : Moving p D := by
  intro α _ J _ c q U C W hb hs hi hd hu hc hw F
  apply continuous_iff_continuousAt.mpr
  intro a
  exact tendsto_order.mpr ⟨moving_lower hD c q U C W hb hs hi hd hu hc hw F a,
    moving_upper c q U C W hb hs hu hc hw F a⟩

end Milton.P8
