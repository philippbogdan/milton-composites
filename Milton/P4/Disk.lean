import Milton.P4.Cut
import Milton.P4.Spectral

/-!
A disk test for conditional averages. Roots do not need to be
ordered continuously. The lower bound on a separated product gives
openness for interior zeros, and compactness treats a closed disk.
-/
noncomputable section
namespace Milton.P4
open Set

variable {V : Type} [NormedAddCommGroup V]
variable {F : V → ℂ → ℂ} {L : V → ℝ} {n : ℕ} {c : ℂ} {r : ℝ}

def Outside (F : V → ℂ → ℂ) (c : ℂ) (r : ℝ) (x : V) : Prop :=
  ∀ z, ‖z-c‖ ≤ r → F x z ≠ 0

def OnCircle (F : V → ℂ → ℂ) (c : ℂ) (r : ℝ) (x : V) : Prop :=
  ∃ z, ‖z-c‖ = r ∧ F x z = 0

/-- A scale zero is harmless if the polynomial then becomes constant. -/
structure Family (n : ℕ) (L : V → ℝ) (F : V → ℂ → ℂ) : Prop where
  continuous : Continuous (fun p : V × ℂ => F p.1 p.2)
  lead : Continuous L
  nonneg : ∀ x, 0 ≤ L x
  split : ∀ x, 0 < L x → Factors n (L x) (F x)
  flat : ∀ x, L x = 0 → ∀ z w, F x z = F x w

def InnerTest (n : ℕ) (L : V → ℝ) (F : V → ℂ → ℂ) (c : ℂ) (r : ℝ) (x : V) : Prop :=
  ∃ z : ℂ, ∃ d : ℝ, 0 < d ∧ ‖z-c‖ + d < r ∧ ‖F x z‖ < L x * d^n

variable (hf : Family n L F)

include hf

theorem Family.cases (hr : 0 ≤ r) (x : V) (hn : ¬ OnCircle F c r x) :
    Outside F c r x ∨ InnerTest n L F c r x := by
  by_cases ho : Outside F c r x
  · exact .inl ho
  right
  unfold Outside at ho
  push Not at ho
  obtain ⟨z, hz, he⟩ := ho
  have hs : ‖z-c‖ < r := lt_of_le_of_ne hz (fun e => hn ⟨z,e,he⟩)
  have hL : 0 < L x := by
    apply lt_of_le_of_ne (hf.nonneg _)
    intro h
    apply hn
    refine ⟨c + r, ?_, (hf.flat x h.symm _ z).trans he⟩
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
  have hd : 0 < (r-‖z-c‖)/2 := by linarith
  refine ⟨z, _, hd, by linarith, ?_⟩
  rw [he, norm_zero]
  positivity

theorem Family.disjoint (x : V) (ho : Outside F c r x) (hi : InnerTest n L F c r x) :
    False := by
  obtain ⟨z,d,hd,hz,he⟩ := hi
  have hL : 0 < L x := pos_of_mul_pos_left ((norm_nonneg _).trans_lt he) (by positivity)
  obtain ⟨w,hw,h⟩ := (hf.split x hL).near hL.le hd.le he
  apply ho w _ hw
  rw [norm_sub_rev] at h
  linarith [norm_sub_le_norm_sub_add_norm_sub w z c]

theorem Family.open_inner (c : ℂ) (r : ℝ) : IsOpen {x | InnerTest n L F c r x} := by
  rw [isOpen_iff_forall_mem_open]
  intro x h
  obtain ⟨z,d,hd,hz,he⟩ := h
  have hu : Continuous (fun x => F x z) := hf.continuous.comp (continuous_id.prodMk continuous_const)
  exact ⟨{x | ‖F x z‖ < L x * d^n}, fun _ hx => ⟨z,d,hd,hz,hx⟩,
    isOpen_lt hu.norm (hf.lead.mul continuous_const), he⟩


theorem Family.path (c : ℂ) (r : ℝ) {γ : ℝ → V} (hγ : Continuous γ) :
    ∃ U : Set ℝ, IsOpen U ∧ ∀ u ∈ Icc (0:ℝ) 1, (u ∈ U ↔ Outside F c r (γ u)) := by
  let P : ℝ × ℂ → ℂ := fun p => F (γ p.1) p.2
  have hc : Continuous P := hf.continuous.comp ((hγ.comp continuous_fst).prodMk continuous_snd)
  let K := (Icc (0:ℝ) 1 ×ˢ Metric.closedBall c r) ∩ {p | P p = 0}
  have hk : IsCompact K := (isCompact_Icc.prod (isCompact_closedBall c r)).inter_right
    (isClosed_eq hc continuous_const)
  refine ⟨(Prod.fst '' K)ᶜ, (hk.image continuous_fst).isClosed.isOpen_compl, ?_⟩
  intro u hu
  constructor
  · intro hx z hz he
    exact hx ⟨(u,z), ⟨⟨hu, by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz⟩, he⟩, rfl⟩
  · intro ho he
    obtain ⟨⟨v,z⟩, ⟨⟨_,hz⟩, hv⟩, rfl⟩ := he
    exact ho z (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz) hv

theorem Family.passage (c : ℂ) (hr : 0 ≤ r) :
    Passage (Outside F c r) (OnCircle F c r) := by
  intro γ hγ h₀ hn
  obtain ⟨U, hu, hu'⟩ := hf.path c r hγ
  let T := γ ⁻¹' {x | InnerTest n L F c r x}
  have ht : IsOpen T := (hf.open_inner c r).preimage hγ
  have he : Icc (0:ℝ) 1 ⊆ U ∪ T := fun u hv =>
    (hf.cases hr _ (hn u hv)).imp_left (hu' u hv).mpr
  by_contra h
  have h₁ : (1:ℝ) ∈ T := (hf.cases hr _ (hn _ (right_mem_Icc.mpr zero_le_one))).resolve_left h
  have h₀' : (0:ℝ) ∈ U := (hu' _ (left_mem_Icc.mpr zero_le_one)).mpr h₀
  obtain ⟨v, hv₀, hv, hv'⟩ := isPreconnected_Icc U T hu ht he
    ⟨0, left_mem_Icc.mpr zero_le_one, h₀'⟩ ⟨1, right_mem_Icc.mpr zero_le_one, h₁⟩
  exact hf.disjoint (γ v) ((hu' v hv₀).mp hv) hv'

end Milton.P4
