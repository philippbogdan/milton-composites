import Milton.P8.Fourier

/-!
Necessary side of the test in both limiting procedures. The moment hull
is compact for each fixed root. Thus a single subsequence of moments
serves every block test in the limit, including at singular responses.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic Set Filter Topology
open scoped InnerProductSpace

variable {d : ℕ} {p : Phase} {f : ℝ} {D T M R : Tensor d}

theorem block_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → ℝ} {A N : ι → Tensor d}
    (hf : Tendsto u l (𝓝 f)) (hT : Tendsto A l (𝓝 T)) (hM : Tendsto N l (𝓝 M))
    (h : ∀ i, block R (u i) (N i) (A i)) : block R f M T := by
  intro Z Y
  have ht := ((continuous_quad (R.inverse Z)).tendsto T).comp hT
  have hm := ((continuous_quad Y).tendsto M).comp hM
  have hv := (tendsto_const_nhds (x := 1)).sub hf
  have hs := (Real.continuous_sqrt.tendsto _).comp hv
  have h1 := (tendsto_const_nhds (x := ⟪Z,Z⟫_ℝ)).sub ht
  have h2 := ((tendsto_const_nhds (x := (2:ℝ))).mul hs).mul
    (tendsto_const_nhds (x := ⟪Z,Y⟫_ℝ))
  have h3 := hv.mul (tendsto_const_nhds (x := ⟪Y,Y⟫_ℝ))
  exact ge_of_tendsto (((h1.add h2).add h3).add (hf.mul hm))
    (Eventually.of_forall fun i => h i Z Y)

theorem test_of_tendsto (hD : pd D) {u : ℕ → ℝ} {A : ℕ → Tensor d}
    (hf : Tendsto u atTop (𝓝 f)) (hT : Tendsto A atTop (𝓝 T))
    (h : ∀ i, test p D (u i) (A i)) : test p D f T := by
  obtain ⟨R,hR⟩ := root_exists hD
  have ha (i : ℕ) : ∃ M ∈ moments p R, block R (u i) M (A i) := by
    obtain ⟨S,N,hS,hN,hb⟩ := (h i).2
    obtain rfl := root_unique hR hS
    exact ⟨N,hN,hb⟩
  choose N hN hb using ha
  obtain ⟨M,hM,φ,hφ,ht⟩ := (moments_isCompact p hR.1).tendsto_subseq hN
  exact ⟨isClosed_psd.mem_of_tendsto hT (Eventually.of_forall fun i => (h i).1),
    R,M,hR,hM,block_of_tendsto (hf.comp hφ.tendsto_atTop) (hT.comp hφ.tendsto_atTop)
      ht (fun i => hb (φ i))⟩

theorem isClosed_test (p : Phase) (hD : pd D) (f : ℝ) :
    IsClosed {A | test p D f A} := by
  apply IsSeqClosed.isClosed
  intro A T h hT
  exact test_of_tendsto hD tendsto_const_nhds hT h

theorem exactClosure_test (hd : dimOK d) (hD : pd D) (hf : 0 < f) (hf' : f < 1)
    (h : T ∈ exactClosure p D f) : test p D f T := by
  refine closure_minimal ?_ (isClosed_test p hD f) h
  rintro A ⟨c,rfl,hr⟩
  exact response_test hd hD hr hf hf'

theorem fixedClosure_subset (p : Phase) (D : Tensor d) (f : ℝ) (L : Lattice d) :
    fixedClosure p D f L ⊆ exactClosure p D f := by
  apply closure_mono
  rintro A ⟨c,_,hf,hr⟩
  exact ⟨c,hf,hr⟩

theorem fixedClosure_test (hd : dimOK d) (hD : pd D) (hf : 0 < f) (hf' : f < 1)
    {L : Lattice d} (h : T ∈ fixedClosure p D f L) : test p D f T :=
  exactClosure_test hd hD hf hf' (fixedClosure_subset p D f L h)

theorem joint_test (hd : dimOK d) (hD : pd D) (hf : 0 < f) (hf' : f < 1)
    (h : T ∈ joint p D f) : test p D f T := by
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp
    (show (f,T) ∈ closure (regularPairs p D) from h)
  have hft : Tendsto (fun n => (u n).1) atTop (𝓝 f) := (continuous_fst.tendsto (f,T)).comp ht
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((hft.eventually_const_lt hf).and (hft.eventually_lt_const hf'))
  have hn := tendsto_add_atTop_nat N
  refine test_of_tendsto hD (hft.comp hn) (((continuous_snd.tendsto (f,T)).comp ht).comp hn) ?_
  intro i
  obtain ⟨c,_,he,hr⟩ := hu (i+N)
  have h0 := hN (i+N) (Nat.le_add_left _ _)
  change test p D (u (i+N)).1 (u (i+N)).2
  rw [← he]
  rw [← he] at h0
  exact response_test hd hD hr h0.1 h0.2

end Milton.P8
