import Milton.P9.Socket
import Milton.P9.AxialSweep
import Milton.Common.Certificates.RodProfile

/-!
# One profile and one bound for all primary axes

First fix the profile and the spacing. Choose a stress and pressure
bound independent of the requested alignment. Later, after choosing
the period and the connected correction regions, one can prescribe
arbitrarily small collar loads on every axis.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped ContDiff
variable {d : ℕ} {κ : Type} {p : ℝ → ℝ} {w r B C A ε δ : ℝ}

structure ProfileData (p : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ p
  inside : tsupport p ⊆ Ioo (-1:ℝ) 1
  mass : (∫ s, p s) = 1
  center : (∫ s, s * p s) = 0

theorem profile_data : ∃ p, ProfileData p := by
  obtain ⟨_,_,h⟩ := Milton.Elastic.Frame.rod_profile
  obtain ⟨p,_,_,_,hs,_,_,hm,hz,hi,ht,_⟩ := h 1 Nat.one_pos
  refine ⟨p,hs,ht.trans (iUnion_subset fun j => ?_),hm,hz⟩
  exact Ioo_subset_Ioo (hi j).1.le (hi j).2.2.le

theorem eventually_small (hδ : 0 < δ) : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ δ :=
  ((gt_mem_nhds hδ : ∀ᶠ t in 𝓝 0, t < δ).mono fun _ ht => ht.le).filter_mono
    nhdsWithin_le_nhds

theorem finite_minor [Fintype κ] {f : κ → ℝ} (hp : ∀ i, 0 < f i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ f i := by
  have h : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i, δ ≤ f i :=
    eventually_all.mpr fun i => eventually_small (hp i)
  have hp' : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  exact (hp'.and h).exists

theorem Sweep.mono {i : Fin d} {hr : 0 < r} {o m l : X d} {hm : m i = 1} {hl : l i = 1}
    {a b : ℝ} {σ : Field d} {P Q : X d → ℝ} {g : X d → X d}
    (h : Sweep i p w r hr B C ε o m l hm hl a b σ P Q g) (he : C ≤ A) :
    Sweep i p w r hr B A ε o m l hm hl a b σ P Q g :=
  { h with
    stress_bound := fun x => (h.stress_bound x).trans he
    lower_bound := fun x => (h.lower_bound x).trans he
    upper_bound := fun x => (h.upper_bound x).trans he }

def Sweeps (d : ℕ) (p : ℝ → ℝ) (w : ℝ) (hr : 0 < w/16) (B C ε δ : ℝ) : Prop :=
  ∀ (i : Fin d) (o m l : X d) (h₁ : m i = 1) (h₂ : l i = 1) (a b : ℝ),
    ‖m‖ ≤ B → ‖l‖ ≤ B → |a| ≤ B → |b| ≤ B → ‖m-l‖ ≤ δ → |a-b| ≤ δ →
    ∃ σ P Q g, Sweep i p w (w/16) hr B C ε o m l h₁ h₂ a b σ P Q g

theorem multi_sweep (hd : 2 ≤ d) (hp : ProfileData p) (hw : 0 < w)
    (hw' : w < 1/64) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      Sweeps d p w (by positivity) B C ε δ := by
  have hr : 0 < w/16 := by positivity
  choose A hA h using fun i : Fin d => sweep_exists hd i hp.smooth hp.inside hp.mass
    hp.center hw (by linarith) hr le_rfl hB
  obtain ⟨C,hC,hc⟩ := finite_major A
  refine ⟨C,by linarith,fun ε hε => ?_⟩
  choose t ht hu using fun i => h i ε hε
  obtain ⟨δ,hδ,he⟩ := finite_minor ht
  refine ⟨δ,hδ,?_⟩
  intro i o m l h₁ h₂ a b hm hl ha hb hv hz
  obtain ⟨σ,P,Q,g,hs⟩ := hu i o m l h₁ h₂ a b hm hl ha hb (hv.trans (he i)) (hz.trans (he i))
  exact ⟨σ,P,Q,g,hs.mono (hc i).le⟩

end Milton.P9
