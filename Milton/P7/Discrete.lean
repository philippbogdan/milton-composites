import Milton.P7.Bridge
import Milton.P7.Semi

/-!
Centered differences and a monotone discrete obstacle solver. All the functions
in this part are defined on the physical cover. The comparison principle works
for nonperiodic majorants as well.
-/

noncomputable section
namespace Milton.P7

open Filter Set
open scoped Topology RealInnerProductSpace

def PeriodicOnPlane (f : Plane → ℝ) : Prop :=
  ∀ p : Plane, projected p = 0 → ∀ x : Plane, f (x+p) = f x

def second (v : Plane) (f : Plane → ℝ) (x : Plane) : ℝ :=
  f (x+v) + f (x-v) - 2 * f x

def lap (h : ℝ) (f : Plane → ℝ) (x : Plane) : ℝ :=
  second (h • dir 0) f x + second (h • dir 1) f x

def smoothStep (c h : ℝ) (f : Plane → ℝ) (x : Plane) : ℝ :=
  (f (x + h • dir 0) + f (x - h • dir 0) + f (x + h • dir 1) +
    f (x - h • dir 1) - c * h^2) / 4

lemma smoothStep_upper {c h : ℝ} {f : Plane → ℝ} {x : Plane} :
    smoothStep c h f x ≤ f x ↔ lap h f x ≤ c * h^2 := by
  unfold smoothStep lap second
  constructor <;> intro H <;> linarith

lemma smoothStep_eq {c h : ℝ} {f : Plane → ℝ} {x : Plane} :
    smoothStep c h f x = f x ↔ lap h f x = c * h^2 := by
  unfold smoothStep lap second
  constructor <;> intro H <;> linarith

lemma smoothStep_mono {c h : ℝ} {f g : Plane → ℝ} (hfg : f ≤ g) :
    smoothStep c h f ≤ smoothStep c h g := by
  intro x
  unfold smoothStep
  gcongr <;> apply hfg

lemma Semi.smoothStep {f : Plane → ℝ} (hf : Semi f) (c h : ℝ) :
    Semi (smoothStep c h f) := by
  intro x y a b ha hb hab
  unfold Milton.P7.smoothStep
  simp only [sub_eq_add_neg]
  linarith only [hf.shift (h • dir 0) x y a b ha hb hab,
    hf.shift (-(h • dir 0)) x y a b ha hb hab, hf.shift (h • dir 1) x y a b ha hb hab,
    hf.shift (-(h • dir 1)) x y a b ha hb hab,
    congrArg (fun r : ℝ => r * (c * h^2)) hab]

lemma PeriodicOnPlane.smoothStep {f : Plane → ℝ} (hf : PeriodicOnPlane f) (c h : ℝ) :
    PeriodicOnPlane (smoothStep c h f) := by
  intro p hp x
  unfold Milton.P7.smoothStep
  simp only [sub_eq_add_neg, add_right_comm x p, hf p hp]

def iterateObstacle (ψ : Plane → ℝ) (c h : ℝ) : ℕ → Plane → ℝ
  | 0 => ψ
  | n+1 => fun x => max (ψ x) (smoothStep c h (iterateObstacle ψ c h n) x)

lemma iterateObstacle_mono (ψ : Plane → ℝ) (c h : ℝ) :
    Monotone (iterateObstacle ψ c h) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => intro x; exact le_max_left _ _
  | succ n ih =>
    intro x
    exact max_le_max le_rfl (smoothStep_mono ih x)

lemma iterateObstacle_semi {ψ : Plane → ℝ} (hψ : Semi ψ) (c h : ℝ) :
    ∀ n, Semi (iterateObstacle ψ c h n)
  | 0 => hψ
  | n+1 => hψ.max ((iterateObstacle_semi hψ c h n).smoothStep c h)

lemma iterateObstacle_periodic {ψ : Plane → ℝ} (hψ : PeriodicOnPlane ψ) (c h : ℝ)
    (n : ℕ) : PeriodicOnPlane (iterateObstacle ψ c h n) := by
  induction n with
  | zero => exact hψ
  | succ n ih =>
    intro p hp x
    simp only [iterateObstacle, hψ p hp, ih.smoothStep c h p hp]

lemma iterateObstacle_compare {ψ g : Plane → ℝ} {c h : ℝ} (hψ : ψ ≤ g)
    (hΔ : ∀ x, lap h g x ≤ c * h^2) (n : ℕ) : iterateObstacle ψ c h n ≤ g := by
  induction n with
  | zero => exact hψ
  | succ n ih =>
    intro x
    exact max_le (hψ x) ((smoothStep_mono ih x).trans (smoothStep_upper.mpr (hΔ x)))

structure DiscreteSolution (ψ : Plane → ℝ) (c h : ℝ) (f : Plane → ℝ) : Prop where
  semi : Semi f
  periodic : PeriodicOnPlane f
  major : ψ ≤ f
  upper : ∀ x, lap h f x ≤ c * h^2
  free : ∀ x, ψ x < f x → lap h f x = c * h^2
  compare : ∀ g : Plane → ℝ, ψ ≤ g → (∀ x, lap h g x ≤ c * h^2) → f ≤ g

lemma lap_const (h b : ℝ) (x : Plane) : lap h (fun _ => b) x = 0 := by
  unfold lap second
  ring

theorem discrete_solution {ψ : Plane → ℝ} {B c : ℝ}
    (hsem : Semi ψ) (hper : PeriodicOnPlane ψ) (hb : ∀ x, |ψ x| ≤ B)
    (hc : 0 ≤ c) (h : ℝ) :
    ∃ f, DiscreteSolution ψ c h f ∧ (∀ x, |f x| ≤ B) := by
  let u := iterateObstacle ψ c h
  have hbound : ∀ n x, u n x ≤ B := by
    intro n x
    apply iterateObstacle_compare (g := fun _ => B) _ _ n x
    · exact fun y => (abs_le.mp (hb y)).2
    · intro y
      rw [lap_const]
      positivity
  let v := fun x => ⨆ n, u n x
  have hle (n x) : u n x ≤ v x :=
    le_ciSup (f := fun m => u m x) ⟨B, by rintro _ ⟨m,rfl⟩; exact hbound m x⟩ n
  have hlt (x) : ψ x ≤ v x := hle 0 x
  have hl (x) : Tendsto (fun n => u n x) atTop (𝓝 (v x)) := by
    have m : Monotone (fun n => u n x) := fun _ _ hnm => iterateObstacle_mono ψ c h hnm x
    exact tendsto_atTop_ciSup m ⟨B, by rintro _ ⟨n,rfl⟩; exact hbound n x⟩
  have fixed (x) : v x = max (ψ x) (smoothStep c h v x) := by
    have m : Tendsto (fun n => smoothStep c h (u n) x) atTop (𝓝 (smoothStep c h v x)) := by
      unfold smoothStep
      exact (((((hl _).add (hl _)).add (hl _)).add (hl _)).sub_const _).div_const _
    apply tendsto_nhds_unique ((hl x).comp (tendsto_add_atTop_nat 1))
    exact tendsto_const_nhds.max m
  refine ⟨v, ⟨Semi.limit (iterateObstacle_semi hsem c h) hl, ?_, hlt, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp x
    apply tendsto_nhds_unique (hl (x+p))
    exact (hl x).congr (fun n => (iterateObstacle_periodic hper c h n p hp x).symm)
  · intro x
    exact smoothStep_upper.mp ((le_max_right _ _).trans_eq (fixed x).symm)
  · intro x hx
    apply smoothStep_eq.mp
    rcases max_choice (ψ x) (smoothStep c h v x) with he | he
    · exact (hx.ne (by rw [← he, ← fixed])).elim
    · exact ((fixed x).trans he).symm
  · intro g hψ hΔ x
    exact ciSup_le fun n => iterateObstacle_compare hψ hΔ n x
  · intro x
    exact abs_le.mpr ⟨(abs_le.mp (hb x)).1.trans (hlt x), ciSup_le fun n => hbound n x⟩

end Milton.P7
