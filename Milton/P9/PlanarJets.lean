import Milton.P9.PlanarAiry

/-! Uniform estimates on value, first derivatives and second derivatives.
All constants are independent of the size of the square period. -/

noncomputable section
namespace Milton.P9.Planar
open Milton.Elastic Milton.P11 Set Filter Topology
open scoped ContDiff

structure Jet (B : ℝ) (f : Pt → ℝ) (x : Pt) : Prop where
  sm : ContDiff ℝ ∞ f
  one : 1 ≤ B
  value : |f x| ≤ B
  first : ∀ j, |partialX j f x| ≤ B
  second : ∀ i j, |partialX i (partialX j f) x| ≤ B

namespace Jet
variable {B C : ℝ} {f g : Pt → ℝ} {x : Pt}

theorem pos (h : Jet B f x) : 0 < B := zero_lt_one.trans_le h.one

theorem mono (h : Jet B f x) (hB : B ≤ C) : Jet C f x :=
  ⟨h.sm,h.one.trans hB,h.value.trans hB,fun j => (h.first j).trans hB,
    fun i j => (h.second i j).trans hB⟩

theorem congr (h : Jet B f x) (hg : ContDiff ℝ ∞ g) (he : g =ᶠ[𝓝 x] f) : Jet B g x := by
  refine ⟨hg,h.one,?_,?_,?_⟩
  · rw [he.self_of_nhds]; exact h.value
  · intro j
    rw [partialX_congr he]
    exact h.first _
  · intro i j
    rw [partialX_congr (partialX_local he j)]
    exact h.second _ _

theorem constant {v : ℝ} (hB : 1 ≤ B) (hv : |v| ≤ B) (x : Pt) :
    Jet B (fun _ => v) x := by
  have he (j : I) : partialX j (fun _ : Pt => v) = fun _ => 0 :=
    funext (partialX_const _ _)
  refine ⟨contDiff_const,hB,hv,?_,?_⟩ <;>
    simp only [he,partialX_const,abs_zero,show 0 ≤ B by linarith,implies_true]

theorem coord (i : I) (hB : 1 ≤ B) (hx : |x i| ≤ B) :
    Jet B (fun y => y i) x := by
  have he (j : I) : partialX j (fun y : Pt => y i) = fun _ => if j=i then 1 else 0 :=
    funext (partial_coord i j)
  refine ⟨by fun_prop,hB,hx,fun j => ?_,fun k j => ?_⟩
  · rw [partial_coord]
    split <;> simp <;> linarith
  · rw [he,partialX_const,abs_zero]
    linarith

theorem add (h : Jet B f x) (k : Jet C g x) : Jet (B+C) (fun y => f y+g y) x := by
  refine ⟨h.sm.add k.sm,by linarith [h.one,k.one],(abs_add_le _ _).trans
    (add_le_add h.value k.value),fun i => ?_,fun i j => ?_⟩
  · rw [partialX_add h.sm k.sm]
    exact (abs_add_le _ _).trans (add_le_add (h.first _) (k.first _))
  · rw [partial_sum₂ h.sm k.sm]
    exact (abs_add_le _ _).trans (add_le_add (h.second _ _) (k.second _ _))

theorem sub (h : Jet B f x) (k : Jet C g x) : Jet (B+C) (fun y => f y-g y) x := by
  refine ⟨h.sm.sub k.sm,by linarith [h.one,k.one],(abs_sub _ _).trans
    (add_le_add h.value k.value),fun i => ?_,fun i j => ?_⟩
  · rw [partialX_sub h.sm k.sm]
    exact (abs_sub _ _).trans (add_le_add (h.first _) (k.first _))
  · rw [partial_sub₂ h.sm k.sm]
    exact (abs_sub _ _).trans (add_le_add (h.second _ _) (k.second _ _))

private theorem product {a b : ℝ} (h : |a| ≤ B) (k : |b| ≤ C) : |a*b| ≤ B*C := by
  rw [abs_mul]
  exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)

theorem mul (h : Jet B f x) (k : Jet C g x) : Jet (4*(B*C)) (fun y => f y*g y) x := by
  have hh : 1 ≤ B*C := one_le_mul_of_one_le_of_one_le h.one k.one
  have rev {a b : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ B) : |a*b| ≤ B*C :=
    (product ha hb).trans_eq (mul_comm _ _)
  refine ⟨h.sm.mul k.sm,by linarith,(product h.value k.value).trans (by linarith),
    fun i => ?_,fun i j => ?_⟩
  · rw [partialX_mul h.sm k.sm]
    exact (abs_add_le _ _).trans ((add_le_add (product h.value (k.first _))
      (rev k.value (h.first _))).trans (by linarith))
  · rw [partial_prod₂ h.sm k.sm]
    exact (abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add (product h.value (k.second _ _))
        (rev (k.first _) (h.first _))))
      ((abs_add_le _ _).trans (add_le_add (rev k.value (h.second _ _))
        (product (h.first _) (k.first _))))).trans (by linarith))

theorem translate {a : Pt} (h : Jet B f (x-a)) : Jet B (fun z => f (z-a)) x := by
  have ht {p : Pt → ℝ} (hp : ContDiff ℝ ∞ p) (j : I) :
      partialX j (fun z => p (z-a)) = fun z => partialX j p (z-a) := by
    funext z
    have hd := ((hp.differentiable (by simp) (z-a)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const a)).fderiv
    change fderiv ℝ (fun y => p (y-a)) z = _ at hd
    unfold partialX
    rw [hd]
    rfl
  refine ⟨h.sm.comp (contDiff_id.sub contDiff_const),h.one,h.value,fun j => ?_,fun i j => ?_⟩
  · rw [ht h.sm]; exact h.first _
  · rw [ht h.sm,ht (partialX_contDiff h.sm _)]; exact h.second _ _

theorem comp {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (hC : 1 ≤ C)
    (hF₀ : |F (f x)| ≤ C) (hF₁ : |deriv F (f x)| ≤ C) (hF₂ : |deriv (deriv F) (f x)| ≤ C)
    (hf : ContDiff ℝ ∞ f) (hB : 1 ≤ B)
    (h₁ : ∀ j, |partialX j f x| ≤ B) (h₂ : ∀ i j, |partialX i (partialX j f) x| ≤ B) :
    Jet (C+C*B+(C*B+C*B*B)) (fun z => F (f z)) x := by
  have hs : ContDiff ℝ ∞ (fun z => deriv F (f z)) := (smooth_deriv hF).comp hf
  have he (j : I) : partialX j (fun z => F (f z)) =
      fun z => deriv F (f z)*partialX j f z := funext (partial_comp hF hf j)
  have hh : 1 ≤ C*B := one_le_mul_of_one_le_of_one_le hC hB
  have hh' : 1 ≤ C*B*B := one_le_mul_of_one_le_of_one_le hh hB
  refine ⟨hF.comp hf,by linarith,hF₀.trans (by linarith),fun j => ?_,fun i j => ?_⟩
  · rw [he]
    exact (product hF₁ (h₁ _)).trans (by linarith)
  · rw [he,partialX_mul hs (partialX_contDiff hf _),partial_comp (smooth_deriv hF) hf]
    apply (abs_add_le _ _).trans
    have h' := product (h₁ j) (product hF₂ (h₁ i))
    rw [mul_comm B (C*B)] at h'
    exact (add_le_add (product hF₁ (h₂ _ _)) h').trans (by linarith)

end Jet
end Milton.P9.Planar
