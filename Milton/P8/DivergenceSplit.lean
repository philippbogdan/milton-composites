import Milton.P8.DualExists

/-!
Orthogonal splitting on the entire physical period. The datum need
only be in L² on that period. The representatives of both summands
are periodic on the cover.
-/
noncomputable section
namespace Milton.P8.Divergence
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped InnerProductSpace
variable {d : ℕ} {c : Cell d}

private theorem projection {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (S : E → Prop) (h0 : S 0)
    (hadd : ∀ x y, S x → S y → S (x + y)) (hsmul : ∀ (r : ℝ) x, S x → S (r • x))
    (hcl : ∀ (u : ℕ → E) (z : E), Tendsto u atTop (𝓝 z) → (∀ i, S (u i)) → S z)
    (b : E) : ∃ u : E, S u ∧ ∀ w, S w → ⟪w,b-u⟫_ℝ = 0 := by
  let W : Submodule ℝ E := {
    carrier := {x | S x}
    zero_mem' := h0
    add_mem' := fun {_ _} => hadd _ _
    smul_mem' := hsmul }
  let U := W.topologicalClosure
  let u := U.starProjection b
  have hu : u ∈ closure (W : Set E) := (U.orthogonalProjectionOnto b).property
  obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp hu
  refine ⟨u,hcl w u ht hw,fun v hv => ?_⟩
  exact (U.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal b)
    v (W.le_topologicalClosure hv)

private theorem strain_rep {u : Full c} (hu : fluctuation c u) :
    ∃ z, strain c 0 z ∧ ⇑u =ᵐ[c.avg] z := by
  obtain ⟨w,G,hg,he⟩ := hu
  refine ⟨fun x => sym (G x),⟨⟨?_,memLp_sym hg.2.2.2.1,?_⟩,w,G,hg,?_⟩,he⟩
  · exact fun n x => congrArg sym (hg.2.1 n x)
  · change (∫ x, (symMap d) (G x) ∂c.avg) = 0
    rw [(symMap d).integral_comp_comm (hg.2.2.2.1.integrable (by norm_num)),
      weakGradient_mean hg,map_zero]
  · exact Eventually.of_forall fun _ => (zero_add _).symm

theorem decompose {f : Field d} (hf : MemLp f 2 c.avg) :
    ∃ z H y, strain c 0 z ∧ stress c H y ∧ ∀ᵐ x ∂c.avg, f x = z x + y x := by
  let b := hf.toLp f
  obtain ⟨u,hu,horth⟩ := projection (E := ↥(Full c)) (fluctuation c)
    (fluctuation_zero c) fluctuation_add fluctuation_smul
    (fun _ _ ht hw => closed_strain_fluctuations ht hw) b
  obtain ⟨z,hz,hzu⟩ := strain_rep hu
  obtain ⟨H,y,hy,hyu⟩ := stress_of_orthogonal (b-u) horth
  refine ⟨z,H,y,hz,hy,?_⟩
  filter_upwards [Lp.coeFn_sub b u,hzu,hyu,hf.coeFn_toLp] with x hx hz' hy' hb
  change (b-u) x = b x - u x at hx
  change b x = f x at hb
  rw [hy',hz',hb] at hx
  exact (eq_sub_iff_add_eq'.mp hx).symm

theorem split_eye {g : X d → ℝ} (hg : MemLp g 2 c.avg) :
    ∃ z H y, strain c 0 z ∧ stress c H y ∧ ∀ᵐ x ∂c.avg, g x • eye d = z x + y x :=
  decompose (f := fun x => g x • eye d) (memLp_clm hg (ContinuousLinearMap.toSpanSingleton ℝ _))

end Milton.P8.Divergence
