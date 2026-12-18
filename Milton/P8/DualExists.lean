import Milton.P8.ClosedStrain
import Milton.P8.DualRecovery

/-!
The stress annihilator consists of compatible strains on the whole cell.
The proof uses exact periodic representatives and closedness of the
symmetric gradient space, also for a cell of zero or singular response.
-/

noncomputable section
namespace Milton.P8

open Milton.Elastic MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

variable {d : ℕ} {c : Cell d} {p : Phase} {F H : V d} {z y : Field d}
variable {A D : Tensor d}

theorem annihilator_closed {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (S : E → Prop) (h0 : S 0)
    (hadd : ∀ x y, S x → S y → S (x + y)) (hsmul : ∀ (r : ℝ) x, S x → S (r • x))
    (hcl : ∀ (u : ℕ → E) (z : E), Tendsto u atTop (𝓝 z) → (∀ i, S (u i)) → S z)
    (z : E) (hz : ∀ b, (∀ u, S u → ⟪u,b⟫_ℝ = 0) → ⟪b,z⟫_ℝ = 0) : S z := by
  let W : Submodule ℝ E := {
    carrier := {x | S x}
    zero_mem' := h0
    add_mem' := fun {_ _} => hadd _ _
    smul_mem' := hsmul }
  have hm : z ∈ Wᗮᗮ := (Wᗮ.mem_orthogonal _).mpr fun b hb =>
    hz b ((W.mem_orthogonal _).mp hb)
  rw [Submodule.orthogonal_orthogonal_eq_closure] at hm
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp (show z ∈ closure (W : Set E) from hm)
  exact hcl u z ht hu

def fluctuation (c : Cell d) (u : Full c) : Prop :=
  ∃ w G, weakGradient c w G ∧ ⇑u =ᵐ[c.avg] fun x => sym (G x)

theorem fluctuation_zero (c : Cell d) : fluctuation c 0 := by
  refine ⟨0,0,weakGradient_zero c,?_⟩
  filter_upwards [Lp.coeFn_zero (V d) 2 c.avg] with x hx
  rw [hx, Pi.zero_apply, Pi.zero_apply, sym_zero]

theorem fluctuation_add (b u : Full c) (hb : fluctuation c b) (hu : fluctuation c u) :
    fluctuation c (b+u) := by
  obtain ⟨w,G,hw,hb⟩ := hb
  obtain ⟨v,K,hv,hu⟩ := hu
  refine ⟨_,_,weakGradient_add hw hv,?_⟩
  filter_upwards [Lp.coeFn_add b u,hb,hu] with x h hx hy
  rw [h, Pi.add_apply, hx, hy, Pi.add_apply, sym_add]

theorem fluctuation_smul (r : ℝ) (b : Full c) (hb : fluctuation c b) :
    fluctuation c (r • b) := by
  obtain ⟨w,G,hw,hb⟩ := hb
  refine ⟨_,_,weakGradient_smul hw r,?_⟩
  filter_upwards [Lp.coeFn_smul r b,hb] with x h hx
  rw [h, Pi.smul_apply, hx, Pi.smul_apply, sym_smul]

theorem stress_of_orthogonal (b : Full c)
    (hb : ∀ u, fluctuation c u → ⟪u,b⟫_ℝ = 0) :
    ∃ H y, stress c H y ∧ ⇑b =ᵐ[c.avg] y := by
  obtain ⟨y,hp,hy⟩ := periodic_representative c (⇑b)
  have hm := (memLp_congr_ae hy).mpr (Lp.memLp b)
  refine ⟨_,y,⟨⟨hp,hm,rfl⟩,?_⟩,hy.symm⟩
  intro w G hG
  have hi := memLp_sym hG.2.2.2.1
  have ho := hb (hi.toLp _) ⟨w,G,hG,hi.coeFn_toLp⟩
  rw [L2.inner_def] at ho
  refine Eq.trans (integral_congr_ae ?_) ho
  filter_upwards [hi.coeFn_toLp,hy] with x hx hy
  rw [hx,hy]

theorem stress_work_shift (hy : atMean c H y)
    (h : ∀ t, primal c .rigid 0 t → (∫ x, ⟪t x,y x⟫_ℝ ∂c.avg) = 0)
    (hz : stress c F z) :
    (∫ x, ⟪z x,y x - H⟫_ℝ ∂c.avg) = 0 := by
  have ht : primal c .rigid 0 (z - fun _ => F) := by
    simpa using primal_sub (p := .rigid) hz (primal_const c .rigid F)
  have he := h _ ht
  have hm := hz.1.2.1
  have hn := hy.2.1
  have hc : (∫ x, ⟪z x,H⟫_ℝ ∂c.avg) = ⟪F,H⟫_ℝ :=
    work (p := .rigid) hz (primal_const c .void H)
  simp only [Pi.sub_apply, inner_sub_left] at he
  rw [integral_sub (integrable_inner hm hn) (integrable_inner (memLp_const F) hn),
    integral_inner (hn.integrable (by norm_num)), hy.2.2] at he
  simp only [inner_sub_right]
  rw [integral_sub (integrable_inner hm hn) (integrable_inner hm (memLp_const H)), hc]
  exact he

theorem dualCharacterization_rigid (c : Cell d) : dualCharacterization c .rigid := by
  intro H y hy h
  let f := fun x => y x - H
  have hm : MemLp f 2 c.avg := hy.2.1.sub (memLp_const H)
  have hf : fluctuation c (hm.toLp f) := by
    refine annihilator_closed (E := ↥(Full c)) (fluctuation c)
      (fluctuation_zero c) fluctuation_add fluctuation_smul
      (fun _ _ ht hu => closed_strain_fluctuations ht hu) _ ?_
    intro b hb
    obtain ⟨F,z,hz,he⟩ := stress_of_orthogonal b hb
    rw [L2.inner_def]
    refine Eq.trans (integral_congr_ae ?_) (stress_work_shift hy h hz)
    filter_upwards [he,hm.coeFn_toLp] with x hx hv
    rw [hx,hv]
  obtain ⟨w,G,hG,he⟩ := hf
  refine ⟨hy,w,G,hG,?_⟩
  filter_upwards [hm.coeFn_toLp.symm.trans he] with x hx
  change y x - H = sym (G x) at hx
  exact (sub_eq_iff_eq_add'.mp hx)

/-- The two work characterizations hold on every whole cell. -/
theorem dual_characterization (c : Cell d) (p : Phase) :
    dualCharacterization c p := by
  cases p
  · exact dualCharacterization_void c
  · exact dualCharacterization_rigid c

/-- The projected dual attains the cost for this load, even when the
response has a kernel and the original infimum is not attained. -/
theorem dual_exists (hD : pd D) (hA : response c p D A) (F : V d) :
    ∃ y, dual c p (A F) y ∧ energy c D.inverse y = quad A F :=
  dual_exists_of_characterization hD hA (dual_characterization c p) F

end Milton.P8
