import Milton.P9.LinkLoads
import Milton.P9.CentralBlock
import Milton.P9.PeriodJoin

/-!
The terminal loads needed by a crossing network. The allowable
stress perturbation may depend on the period. The stress bound is
uniform over all the periods and all the prescribed face pressures.
-/
noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 MeasureTheory Set Central

theorem block_link {d : ℕ} (hd : 3 ≤ d) (S D : V d) (hD : (∑ i, column D i) = 0)
    {w : ℝ} (hw : 0 < w) (hw' : w < 1/64) (B : ℝ) (hb : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 4 ≤ M → ∀ L : Lattice d,
      (∀ x, L x = (M:ℝ) • x) → volume.real (openPeriod L) = (M:ℝ)^d →
      ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → η ≤ ε → ∀ P Q : FacePressure d M,
        (∀ i k, TileLoad i k ((M:ℝ)-6*w) ((M:ℝ)-3*w) M B (P i k)) →
        (∀ i k, TileLoad i k (3*w) (6*w) 0 B (Q i k)) →
        ∃ σ : Field d, Link L M w S σ (demand S (S-η • D) P Q) ∧ ∀ x, ‖σ x‖ ≤ C := by
  obtain ⟨C,hC,hs⟩ := central_block hd S D hD hw hw' B hb
  refine ⟨C,hC,?_⟩
  intro M hM L hL hv
  have h : Size M w := ⟨by exact_mod_cast hM,hw,hw'⟩
  obtain ⟨ε,hε,he⟩ := hs M hM
  refine ⟨ε,hε,?_⟩
  intro η hη hη' P Q hp hq
  obtain ⟨σ,hσ,hi,hb',hc,hdiv⟩ := he η hη hη' P Q hp hq
  have hP : Ready w B true P := fun i k => pressure_high h (hp i k)
  have hQ : Ready w B false Q := fun i k => pressure_low h (hq i k)
  refine ⟨σ,⟨hσ,hi,hc,?_⟩,hb'⟩
  exact ⟨fun x => -total (S-η • D) P x,faceLoad S Q,
    (hP.smooth _).continuous.neg,
    fun i => continuous_finsetSum _ fun k _ => (hq i k).smooth.continuous.smul continuous_const,
    common_inside h hL hp _,fun i _ hx => (moving_inside h hL hq S i hx).1,
    fun i _ hx => (moving_inside h hL hq S i hx).2,
    hdiv,demand_eq hL S _ P Q,link_flux hd h hL hv hQ S⟩

theorem Link.load_integrable {d : ℕ} {L : Lattice d} {f : X d → X d}
    (hf : Continuous f) (hi : tsupport f ⊆ openPeriod L) (j : Fin d) :
    Integrable (fun x => f x j) :=
  ((continuous_apply j).comp hf).integrable_of_hasCompactSupport
    ((compact_of_openPeriod hi).comp_left (g := fun y : X d => y j) rfl)

theorem Link.add {d M : ℕ} {L : Lattice d} {w : ℝ} {S T : V d}
    {σ τ : Field d} {F G : X d → X d} (h : Link L M w S σ F)
    (h' : Link L M w T τ G) :
    Link L M w (S+T) (fun x => σ x + τ x) (fun x => F x + G x) := by
  refine ⟨h.smooth.add h'.smooth,(tsupport_add σ τ).trans (union_subset h.inside h'.inside),
    fun x hx => congrArg₂ (· + ·) (h.center x hx) (h'.center x hx),?_⟩
  obtain ⟨g,f,hg,hf,hgi,hfi,ht,hs,hd,hv⟩ := h.loads
  obtain ⟨g',f',hg',hf',hgi',hfi',ht',hs',hd',hv'⟩ := h'.loads
  refine ⟨g+g',fun i => f i + f' i,hg.add hg',fun i => (hf i).add (hf' i),
    (tsupport_add g g').trans (union_subset hgi hgi'),
    fun i => (tsupport_add _ _).trans (union_subset (hfi i) (hfi' i)),?_,?_,?_,?_⟩
  · intro i x hx
    exact (tsupport_add _ _ hx).elim (ht i x) (ht' i x)
  · intro x
    simp only [divStress_add h.smooth h'.smooth,hs,hs',Pi.add_apply,Finset.sum_add_distrib]
    abel
  · intro x
    simp only [hd,hd',Pi.add_apply,Finset.sum_add_distrib]
    abel
  · intro j k
    have hi (i : Fin d) : (∫ x, (f i + f' i) x j) = (∫ x, f i x j) + ∫ x, f' i x j :=
      integral_add (load_integrable (hf i) (hfi i) j) (load_integrable (hf' i) (hfi' i) j)
    simp only [hi,mul_add,Finset.sum_add_distrib,hv,hv']
    exact (mul_add _ _ _).symm

end Milton.P9
