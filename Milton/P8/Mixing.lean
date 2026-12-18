import Milton.P8.LayerLimit
import Milton.P8.MixContinuity

/-!
The layer law in the joint closure. Positive compression is imposed
only at the limiting pair of tensors. It follows for all sufficiently
late approximants without requiring either child to be invertible.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set Filter Topology

variable {d : ℕ} {p : Phase} {D A B : Tensor d} {n : X d} {f g t : ℝ}

theorem joint_of_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → ℝ} {C : ι → Tensor d}
    (hf : Tendsto u l (𝓝 f)) (hA : Tendsto C l (𝓝 A))
    (h : ∀ᶠ i in l, C i ∈ joint p D (u i)) : A ∈ joint p D f :=
  (show IsClosed (closure (regularPairs p D)) from isClosed_closure).mem_of_tendsto
    (hf.prodMk_nhds hA) h

theorem isClosed_joint (p : Phase) (D : Tensor d) (f : ℝ) :
    IsClosed (joint p D f) := by
  apply IsSeqClosed.isClosed
  intro C A h hA
  exact joint_of_limit tendsto_const_nhds hA (Eventually.of_forall h)

theorem joint_sequence (h : A ∈ joint p D f) :
    ∃ (c : ℕ → Cell d) (C : ℕ → Tensor d),
      Tendsto (fun k => (c k).frac) atTop (𝓝 f) ∧ Tendsto C atTop (𝓝 A) ∧
      (∀ k, (c k).avg (frontier (c k).solid) = 0) ∧ ∀ k, response (c k) p D (C k) := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp
    (show (f,A) ∈ closure (regularPairs p D) from h)
  have hcell k : ∃ c : Cell d, c.avg (frontier c.solid) = 0 ∧
      c.frac = (u k).1 ∧ response c p D (u k).2 := hu k
  choose c hr hc hresp using hcell
  exact ⟨c,fun k => (u k).2,((continuous_fst.tendsto (f,A)).comp ht).congr'
    (Eventually.of_forall fun i => (hc i).symm),
    (continuous_snd.tendsto (f,A)).comp ht,hr,hresp⟩

theorem mix_joint (hloc : LocalTestsAt d) (hd : 2 ≤ d) (hD : pd D)
    (hn : unitNormal n) (ht : t ∈ Icc (0:ℝ) 1)
    (hA : A ∈ joint p D f) (hB : B ∈ joint p D g)
    (hp : pd (jumpMatrix (jump p n) A B t)) :
    mix (jump p n) A B t ∈ joint p D (t*f + (1-t)*g) := by
  obtain ⟨c,a,hf,ha,hr,hac⟩ := joint_sequence hA
  obtain ⟨d',b,hg,hb,hs,hbc⟩ := joint_sequence hB
  have ht' : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
  have hpd := eventually_pd hp (tendsto_jumpMatrix _ ha hb ht')
    (fun k => jumpMatrix_selfAdj _ (hac k).1 (hbc k).1 t)
  apply joint_of_limit ((hf.const_mul t).add (hg.const_mul (1-t)))
    (tendsto_mix hp ha hb ht')
  filter_upwards [hpd] with k hk
  exact layer_regular hloc hd hD (hr k) (hac k) (hs k) (hbc k) hn ht.1 ht.2
    (mix_selfAdj (hac k).1 (hbc k).1 hk) (fun F => ⟨_,mix_stationary hk F⟩)

theorem mix_joint_same (hloc : LocalTestsAt d) (hd : 2 ≤ d) (hD : pd D)
    (hn : unitNormal n) (ht : t ∈ Icc (0:ℝ) 1)
    (hA : A ∈ joint p D f) (hB : B ∈ joint p D f)
    (hp : pd (jumpMatrix (jump p n) A B t)) :
    mix (jump p n) A B t ∈ joint p D f := by
  have h := mix_joint hloc hd hD hn ht hA hB hp
  rwa [show t*f + (1-t)*f = f by ring] at h

end Milton.P8
