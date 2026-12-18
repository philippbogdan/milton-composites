import Milton.P9.JointShift
import Milton.P9.JointBend

/-!
Two operations on axial bands. In each band an axial pressure can be
switched to a product profile and back with a uniform stress bound.
A transverse translation can be split into its coordinate components,
each made on a different band or on one shared band.
-/
noncomputable section
namespace Milton.P9.Joint
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {i : Fin d} {p q : ℝ → ℝ} {B : ℝ}

theorem jet_of_compact (hs : ContDiff ℝ ∞ p) (hc : HasCompactSupport p) :
    ∃ A : ℝ, 0 < A ∧ Jet A p := by
  obtain ⟨a,ha⟩ := hc.exists_bound_of_continuousOn hs.continuous.continuousOn
  obtain ⟨b,hb⟩ := hc.exists_bound_of_continuousOn (smooth_deriv hs).continuous.continuousOn
  obtain ⟨c,hd⟩ := hc.exists_bound_of_continuousOn
    (smooth_deriv (smooth_deriv hs)).continuous.continuousOn
  let A := max 1 (max a (max b c))
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨A,hA,hs,?_,?_,?_⟩
  · intro t
    by_cases ht : t ∈ tsupport p
    · simpa [Real.norm_eq_abs] using (ha t ht).trans (show a ≤ A from
        le_trans (le_max_left _ _) (le_max_right _ _))
    · rw [(jet_zero ht).1,abs_zero]
      exact hA.le
  · intro t
    by_cases ht : t ∈ tsupport p
    · simpa [Real.norm_eq_abs] using (hb t ht).trans (show b ≤ A from
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    · rw [(jet_zero ht).2.1,abs_zero]
      exact hA.le
  · intro t
    by_cases ht : t ∈ tsupport p
    · simpa [Real.norm_eq_abs] using (hd t ht).trans (show c ≤ A from
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    · rw [(jet_zero ht).2.2,abs_zero]
      exact hA.le

structure Band (i : Fin d) (l a b r : ℝ) (p : ℝ → ℝ) (Q : Cross d)
    (σ : Field d) (C : ℝ) : Prop where
  regular : LocalCorrection σ
  bound : ∀ x, ‖σ x‖ ≤ C
  outside : ∀ x, x i ∉ Ioo l r → σ x = 0
  through : ∀ x, x i ∈ Icc a b → background i p x + σ x = load i Q x

theorem band_exists (i : Fin d) (hB : 0 < B) {l a b r : ℝ}
    (hl : -1 ≤ l) (ha : l < a) (hb : b < r) (hr : r ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ p Q, Pressure B p → (∀ j, Pressure B (Q j)) →
      ∃ σ, Band i l a b r p Q σ C := by
  obtain ⟨θ,hs,hc,ht,_,hθ⟩ := smooth_cutoff (isCompact_Icc (a := a) (b := b))
    isOpen_Ioo (show Icc a b ⊆ Ioo l r from
      fun _ h => ⟨ha.trans_le h.1,h.2.trans_lt hb⟩)
  obtain ⟨A,hA,hj⟩ := jet_of_compact hs hc
  obtain ⟨C,hC,h⟩ := shift i hB hA hj (ht.trans (Ioo_subset_Ioo hl hr))
  refine ⟨C,hC,fun p Q hp hQ => ?_⟩
  obtain ⟨σ,hσ⟩ := h (fun _ => p) Q (fun _ => hp) hQ
  exact ⟨σ,hσ.regular,hσ.bound,fun x hx => hσ.outside x (fun he => hx (ht he)),
    fun x hx => hσ.plateau x (hθ _ hx)⟩

theorem interior_coord {x : X d} (hx : x ∈ interior (barBox d)) (j : Fin d) :
    |x j| < 1 := by
  have h : barBox d = univ.pi (fun _ : Fin d => Icc (-1:ℝ) 1) := by
    ext y
    exact ⟨fun z k _ => ⟨z.1 k,z.2 k⟩,
      fun z => ⟨fun k => (z k (mem_univ _)).1,fun k => (z k (mem_univ _)).2⟩⟩
  rw [h,interior_pi_set finite_univ] at hx
  have he := hx j (mem_univ _)
  rw [interior_Icc] at he
  exact abs_lt.mpr he

def carrier (i : Fin d) (p : ℝ → ℝ) (σ : Field d) : Set (X d) :=
  barBox d ∩ tsupport (fun x => background i p x + σ x)

theorem carrier_shape (i : Fin d) (hp : Pressure B p) {σ : Field d}
    (hs : LocalCorrection σ) : JointSet i (carrier i p σ) := by
  refine ⟨isClosed_Icc.inter (isClosed_tsupport _),inter_subset_left,?_⟩
  intro x hx k hk
  rcases tsupport_add (background i p) σ hx.2 with h|h
  · have he := tsupport_smul_subset_left (density (Finset.univ.erase i) (fun _ => p))
      (fun _ => dyad i i) h
    exact abs_lt.mpr (density_support (fun _ => hp) he (by simp [hk] : k ∈ Finset.univ.erase i))
  · exact interior_coord (hs.inside h) k

theorem carrier_off {σ : Field d} {x : X d} (hx : x ∈ barBox d \ carrier i p σ) :
    background i p x + σ x = 0 :=
  image_eq_zero_of_notMem_tsupport (f := fun y => background i p y + σ y)
    (x := x) (fun h => hx.2 ⟨hx.1,h⟩)

theorem carrier_rod {σ : Field d} {a b : ℝ} {Q : Cross d}
    (h : ∀ x, x i ∈ Icc a b → background i p x + σ x = load i Q x)
    {x : X d} (hx : x ∈ carrier i p σ) (ht : x i ∈ Ioo a b) {k : Fin d} (hk : k ≠ i) :
    x k ∈ tsupport (Q k) := by
  by_contra he
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx.2
  have h₁ : ∀ᶠ y in 𝓝 x, y i ∈ Ioo a b :=
    (continuous_apply i).continuousAt.eventually (isOpen_Ioo.eventually_mem ht)
  have h₂ : ∀ᶠ y in 𝓝 x, Q k (y k) = 0 :=
    (continuous_apply k).continuousAt.eventually (notMem_tsupport_iff_eventuallyEq.mp he)
  filter_upwards [h₁,h₂] with y hy hy'
  change background i p y + σ y = 0
  rw [h y (Ioo_subset_Icc_self hy),load,density,Finset.prod_eq_zero (by simp [hk] :
    k ∈ Finset.univ.erase i) hy',zero_smul]

theorem strain_sum (s : Finset (Fin d)) (u : Fin d → X d → X d)
    (hu : ∀ k, ContDiff ℝ ∞ (u k)) (x : X d) :
    sym (jac (fun y => ∑ k ∈ s, u k y) x) = ∑ k ∈ s, sym (jac (u k) x) := by
  have h : jac (fun y => ∑ k ∈ s, u k y) x = ∑ k ∈ s, jac (u k) x := by
    funext j l
    simp only [jac, fderiv_fun_sum (u := s) (A := u)
      (fun k _ => (hu k).differentiable (by simp) x),
      sum_apply,Finset.sum_apply]
  rw [h]
  exact map_sum (Milton.P8.symMap d) _ _

theorem bundle (i : Fin d) {a b : Fin d → ℝ} {l r C : ℝ} (hC : 0 < C)
    {ψ : Fin d → ℝ → ℝ} (hψ : ∀ k, Slide (a k) (b k) C (ψ k))
    (hl : ∀ k, l ≤ a k) (hr : ∀ k, b k ≤ r) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (v : X d) (hv : v i = 0) (J : Set (X d)) {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ x ∈ J, ∀ k ≠ i, x i ∈ Ioo (a k) (b k) →
      |x k - g (x k)| ≤ δ ∧ deriv g (x k) = 0) :
    ∃ u : X d → X d, ContDiff ℝ ∞ u ∧ (∀ x, x i ≤ l → u x = 0) ∧
      (∀ x, r ≤ x i → u x = v) ∧
      ∀ x ∈ J, ‖sym (jac u x)‖ ≤ d * ‖v‖ * C * ‖dyad i i‖ * δ := by
  let s := Finset.univ.erase i
  let u := fun k => bend i k (ψ k) g (v k)
  have hu (k : Fin d) : ContDiff ℝ ∞ (u k) := bend_smooth i k (hψ k).smooth hg _
  refine ⟨fun y => ∑ k ∈ s, u k y,ContDiff.sum (fun k _ => hu k),?_,?_,?_⟩
  · intro x ht
    exact Finset.sum_eq_zero fun k _ =>
      (bend_ends i k (hψ k) g _).1 x (ht.trans (hl k))
  · intro x ht
    have he : (∑ k ∈ s, u k x) = ∑ k ∈ s, v k • axis k :=
      Finset.sum_congr rfl fun k _ => (bend_ends i k (hψ k) g _).2 x ((hr k).trans ht)
    have ht' := Finset.sum_erase_add Finset.univ (fun k => v k • axis k) (Finset.mem_univ i)
    rw [hv,zero_smul,add_zero] at ht'
    refine he.trans (ht'.trans ?_)
    funext j
    simp [Finset.sum_apply,axis,Pi.single_apply]
  · intro x h
    rw [strain_sum s u hu x]
    let M := ‖v‖ * C * δ * ‖dyad i i‖
    have hb (k : Fin d) (hk : k ∈ s) : ‖sym (jac (u k) x)‖ ≤ M :=
      bend_bound i k (hψ k) hC hg v x hδ (hx x h k (Finset.mem_erase.mp hk).1)
    have hs : (s.card : ℝ) ≤ d := by
      exact_mod_cast (show s.card ≤ d from by simpa using s.card_le_univ)
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ M hb).trans ?_)
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hs (by unfold M; positivity)).trans_eq ?_
    unfold M
    ring

structure Rod (N : ℕ) (B : ℝ) (q g : ℝ → ℝ) (a b : Fin N → ℝ) : Prop where
  pressure : Pressure B q
  smooth : ContDiff ℝ ∞ g
  ends : ∀ r, -1 < a r ∧ a r < b r ∧ b r < 1
  cover : tsupport q ⊆ ⋃ r, Ioo (a r) (b r)
  core : ∀ r, ∀ x ∈ Icc (a r) (b r), |x - g x| ≤ (N:ℝ)⁻¹ ∧ deriv g x = 0

theorem rods (hp : Pressure B p) :
    ∃ K : ℝ, 0 < K ∧ Pressure K p ∧
      ∀ N : ℕ, 0 < N → ∃ q g a b, Rod N K q g a b := by
  obtain ⟨C,hC,h⟩ := Milton.Elastic.Frame.rod_profile
  refine ⟨max C B,hC.trans_le (le_max_left _ _),hp.mono (le_max_right _ _),fun N hN => ?_⟩
  obtain ⟨q,g,a,b,hs,hg,hb,hm,hz,he,hu,hg'⟩ := h N hN
  have ht : tsupport q ⊆ Ioo (-1) 1 := by
    intro t h'
    obtain ⟨r,hl,hr⟩ := mem_iUnion.mp (hu h')
    exact ⟨(he r).1.trans hl,hr.trans (he r).2.2⟩
  exact ⟨q,g,a,b,⟨hs,ht,hm,hz,fun t => by
    rw [abs_of_nonneg (hb t).1]
    exact (hb t).2.trans (le_max_left _ _)⟩,hg,he,hu,hg'⟩

end Milton.P9.Joint
