import Milton.Defs.P3
import Milton.P6.Cell

/-!
Use uniqueness to name the mean current of the physical cell. These
choices introduce no extra boundary or regularity assumptions.
-/
noncomputable section
namespace Milton.P3

open MeasureTheory Filter Set Milton.P6
open scoped Topology Classical Milton.P6

private theorem solution_exists (A : Set T) (z : ℂ) (e : Vec) :
    ∃ P : W × W, MeasurableSet A → z ∈ Ω → Solves A z e P.1 P.2 := by
  by_cases h : MeasurableSet A ∧ z ∈ Ω
  · obtain ⟨E,J,hsol⟩ := solves_exists A h.1 z h.2 e
    exact ⟨(E,J),fun _ _ => hsol⟩
  · exact ⟨(0,0),fun ha hz => (h ⟨ha,hz⟩).elim⟩

def electric (A : Set T) (z : ℂ) (e : Vec) : W :=
  (solution_exists A z e).choose.1

def current (A : Set T) (z : ℂ) (e : Vec) : W :=
  (solution_exists A z e).choose.2

theorem solution {A : Set T} (ha : MeasurableSet A) {z : ℂ} (hz : z ∈ Ω) (e : Vec) :
    Solves A z e (electric A z e) (current A z e) :=
  (solution_exists A z e).choose_spec ha hz

def output (A : Set T) (r : Reading) (i : Fin 3) : ℂ :=
  mean (current A r.1 r.2) i

def goal (s : ℂ → ℂ) (r : Reading) (i : Fin 3) : ℂ := s r.1 * r.2 i

/-- One exact material for each finite list of experiments and tolerance. -/
def FiniteFit (f : ℝ) (s : ℂ → ℂ) : Prop :=
  ∀ (D : Finset Reading), (∀ r ∈ D, r.1 ∈ Ω) → ∀ ε : ℝ, 0 < ε →
    ∃ A : Set T, MeasurableSet A ∧ volume.real A = f ∧
      ∀ r ∈ D, ∀ i, ‖output A r i - goal s r i‖ < ε

theorem realizes_finite {f : ℝ} {s : ℂ → ℂ} (h : Realizes f s) : FiniteFit f s := by
  obtain ⟨A,hA,hlim⟩ := h
  intro D hD ε hε
  have hread (r : Reading) (hr : r ∈ D) (i : Fin 3) :
      Tendsto (fun n => output (A n) r i) atTop (𝓝 (goal s r i)) := by
    obtain ⟨E,J,hsol,ht⟩ := hlim r.2
    have hz := hD r hr
    refine ((ht i).tendsto_at hz).congr fun n => ?_
    rw [(solves_unique (hA n).1 hz (hsol n _ hz) (solution (hA n).1 hz r.2)).2]
    rfl
  have hev : ∀ᶠ n in atTop, ∀ r ∈ D, ∀ i, ‖output (A n) r i - goal s r i‖ < ε := by
    apply (eventually_all_finset D).mpr
    intro r hr
    exact eventually_all.mpr fun i => by
      simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp (hread r hr i) ε hε
  obtain ⟨n,hn⟩ := hev.exists
  exact ⟨A n,(hA n).1,(hA n).2,hn⟩

end Milton.P3
