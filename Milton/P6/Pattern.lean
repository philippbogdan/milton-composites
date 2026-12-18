import Milton.P6.Trials
import Milton.P6.Safety
import Milton.P6.Transmission

/-!
Build an actual indicator at every approximation index. The tree is read
from the outside in, and p sends each physical coordinate to its current
label in the diagram. Frequencies are chosen before contrast or load.
-/

noncomputable section
namespace Milton.P6

open MeasureTheory Filter Set Milton.P6.Tree
open scoped Topology Classical InnerProductSpace

/-- If the parent's frequency is N n + 1, the children's frequencies
are greater than (n+1) times the parent's. -/
def finer (N : ℕ → ℕ) : ℕ → ℕ := fun n => (n+1)*(N n + 1)

abbrev Frame := Equiv.Perm (Fin 3)

/-- At each split, cut the current region S with one periodic family of
stripes. The lower bound M tracks the scale of the parent. A is the final
region of phase one inside S. This predicate contains geometry only. -/
inductive Pattern : Tree → Frame → Regions → Regions → (ℕ → ℕ) → Prop where
  | first (p S M) : Pattern P p S S M
  | second (p S M) : Pattern Q p S (fun _ => ∅) M
  | turn {p S A M} {U : Tree} {i j : Fin 3} :
      Pattern U (p.trans (Equiv.swap i j)) S A M → Pattern (.turn i j U) p S A M
  | layer {p : Frame} {S A B : Regions} {M N : ℕ → ℕ} {r : ℕ → ℝ} {U V : Tree}
      {i : Fin 3} {θ : ℝ} (hN : ∀ n, M n ≤ N n) (hr : ∀ n, r n ∈ Icc (0:ℝ) 1)
      (hw : Tendsto r atTop (𝓝 θ))
      (hvol : ∀ n, volume.real (bands (p.symm i) S N r n) = θ * volume.real (S n))
      (hu : Pattern U p (bands (p.symm i) S N r) A (finer N))
      (hv : Pattern V p (rest S (bands (p.symm i) S N r)) B (finer N)) :
      Pattern (.layer i θ U V) p S (fun n => A n ∪ B n) M

def responseIn (t : Tree) (p : Frame) (z : ℂ) (e : Vec3) : Vec3 :=
  fun k => eval t z (p k) * e k

/-- One geometry admits trials for every loading and ratio. -/
structure Built (t : Tree) (p : Frame) (S A : Regions) (M : ℕ → ℕ) : Prop where
  shape : Pattern t p S A M
  part : ∀ n, A n ⊆ S n
  meas : ∀ n, MeasurableSet (A n)
  fraction : ∀ n, volume.real (A n) = frac t * volume.real (S n)
  trials : ∀ z : ℂ, slit z → ∀ e : Vec3, ∃ X Y, Trials S A z e (responseIn t p z e) X Y

namespace Built
variable {p : Frame} {S A B : Regions} {M N : ℕ → ℕ} {r : ℕ → ℝ}
    {U V : Tree} {i j : Fin 3} {θ : ℝ}

theorem first (p : Frame) (S : Regions) (M : ℕ → ℕ)
    (hS : ∀ n, MeasurableSet (S n)) : Built P p S S M := by
  refine ⟨.first p S M, fun _ => Subset.rfl, hS, by simp [frac], ?_⟩
  intro z _ e
  exact ⟨_, _, Trials.leaf (c := z) hS (by intros; simp_all) e (fun _ => rfl)⟩

theorem second (p : Frame) (S : Regions) (M : ℕ → ℕ)
    (hS : ∀ n, MeasurableSet (S n)) : Built Q p S (fun _ => ∅) M := by
  refine ⟨.second p S M, fun _ => empty_subset _, fun _ => MeasurableSet.empty,
    by simp [frac, measureReal_def], ?_⟩
  intro z _ e
  exact ⟨_, _, Trials.leaf (c := 1) hS (by simp) e (fun _ => rfl)⟩

theorem turn (h : Built U (p.trans (Equiv.swap i j)) S A M) :
    Built (.turn i j U) p S A M :=
  ⟨.turn h.shape, h.part, h.meas, h.fraction, h.trials⟩

theorem layer (ht : valid (.layer i θ U V)) (hN : ∀ n, M n ≤ N n)
    (hr : ∀ n, r n ∈ Icc (0:ℝ) 1) (hw : Tendsto r atTop (𝓝 θ))
    (h : Split (p.symm i) θ S (bands (p.symm i) S N r))
    (hu : Built U p (bands (p.symm i) S N r) A (finer N))
    (hv : Built V p (rest S (bands (p.symm i) S N r)) B (finer N)) :
    Built (.layer i θ U V) p S (fun n => A n ∪ B n) M := by
  refine ⟨.layer hN hr hw h.mass hu.shape hv.shape, ?_, ?_, ?_, ?_⟩
  · exact fun n => union_subset ((hu.part n).trans (h.part n)) ((hv.part n).trans sdiff_subset)
  · exact fun n => (hu.meas n).union (hv.meas n)
  · intro n
    have hd : Disjoint (A n) (B n) := by
      exact Set.disjoint_left.mpr (fun _ ha hb => (hv.part n hb).2 (hu.part n ha))
    rw [measureReal_union hd (hv.meas n), hu.fraction, hv.fraction, h.mass, h.mass_rest, frac]
    ring
  intro z hz e
  have hs := safe _ ht z hz
  obtain ⟨a, b, hav, hjump, hcur, hflux⟩ := transmission hs (fun k => e (p.symm k))
  obtain ⟨X, Y, hL⟩ := hu.trials z hz (fun k => a (p k))
  obtain ⟨X', Y', hR⟩ := hv.trials z hz (fun k => b (p k))
  refine ⟨_, _, Trials.join h hu.part hv.part hL hR ?_ ?_ ?_ ?_⟩
  · intro k
    simpa using hav (p k)
  · intro k hk
    exact hjump (p k) (fun h' => hk (p.eq_symm_apply.mpr h'))
  · simpa [responseIn] using hcur
  · intro k
    simpa [responseIn] using hflux (p k)

end Built

/-- The induction is local to an arbitrary parent sequence. Thus even
a fine subpattern inside a changing ply has the same error guarantees. -/
theorem build (t : Tree) (ht : valid t) (p : Frame) (S : Regions) (M : ℕ → ℕ)
    (hS : ∀ n, MeasurableSet (S n)) (hp : ∀ n, 0 < volume.real (S n)) :
    ∃ A, Built t p S A M := by
  induction t generalizing p S M with
  | P => exact ⟨_, Built.first p S M hS⟩
  | Q => exact ⟨_, Built.second p S M hS⟩
  | turn i j U ih =>
    obtain ⟨A, hA⟩ := ih ht (p.trans (Equiv.swap i j)) S M hS hp
    exact ⟨A, hA.turn⟩
  | layer i θ U V left right =>
    obtain ⟨h₀, h₁, hu, hv⟩ := ht
    obtain ⟨N, r, hN, hr, hw, h⟩ := split_exists (p.symm i) θ ⟨h₀, h₁⟩ S hS hp M
    obtain ⟨A, hA⟩ := left hu p _ (finer N) h.meas (by
      intro n
      rw [h.mass]
      exact mul_pos h₀ (hp n))
    obtain ⟨B, hB⟩ := right hv p _ (finer N) h.meas_rest (by
      intro n
      rw [h.mass_rest]
      exact mul_pos (sub_pos.mpr h₁) (hp n))
    exact ⟨_, Built.layer ⟨h₀,h₁,hu,hv⟩ hN hr hw h hA hB⟩

end Milton.P6
