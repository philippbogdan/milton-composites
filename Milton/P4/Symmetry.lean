import Milton.Defs.P4
import Milton.P6.Waves

/-!
# Signed coordinate permutations of a periodic cell

A rotation or reflection acts on field components and on the argument of
the field.  Exactly the same signed permutation acts on its wave vectors.
This preserves the gradient space and its orthogonal complement.
-/

noncomputable section
namespace Milton.P4

open Milton.P6 MeasureTheory
open scoped Milton.P6 Classical InnerProductSpace

abbrev Ix := Fin 3

/-- A symmetry of the cube, recording the input index and sign at each
output index.  A true bit reverses that coordinate. -/
structure Motion where
  p : Equiv.Perm Ix
  flip : Ix → Bool
  deriving Fintype

namespace Motion

def act (r : Motion) {α : Type*} [Neg α] (x : Ix → α) (i : Ix) : α :=
  if r.flip i then -x (r.p i) else x (r.p i)

def inv (r : Motion) : Motion := ⟨r.p.symm, fun i => r.flip (r.p.symm i)⟩

def mul (r s : Motion) : Motion :=
  ⟨r.p.trans s.p, fun i => xor (r.flip i) (s.flip (r.p i))⟩

@[simp] theorem inv_inv (r : Motion) : r.inv.inv = r := by
  cases r
  simp [inv]

section Basic
variable {α : Type*} [InvolutiveNeg α]

@[simp] theorem inv_act (r : Motion) (x : Ix → α) : r.inv.act (r.act x) = x := by
  funext i
  simp only [inv, act, Equiv.apply_symm_apply]
  split <;> simp_all

@[simp] theorem act_inv (r : Motion) (x : Ix → α) : r.act (r.inv.act x) = x := by
  simpa using r.inv.inv_act x

theorem mul_act (r s : Motion) (x : Ix → α) : (r.mul s).act x = r.act (s.act x) := by
  funext i
  simp only [mul, act, Equiv.trans_apply]
  rcases Bool.eq_false_or_eq_true (r.flip i) with h | h <;>
    rcases Bool.eq_false_or_eq_true (s.flip (r.p i)) with h' | h' <;> simp [h, h']

end Basic

theorem continuous_act (r : Motion) : Continuous (r.act : T → T) := by
  apply continuous_pi
  intro i
  unfold act
  split
  · exact (continuous_apply (r.p i)).neg
  · exact continuous_apply (r.p i)

def homeo (r : Motion) : T ≃ₜ T where
  toFun := r.act
  invFun := r.inv.act
  left_inv := r.inv_act
  right_inv := r.act_inv
  continuous_toFun := r.continuous_act
  continuous_invFun := r.inv.continuous_act

theorem preserve (r : Motion) : MeasurePreserving (r.act : T → T) volume volume := by
  let : (volume : Measure UnitAddCircle).IsAddHaarMeasure := by
    change (AddCircle.haarAddCircle (T := (1:ℝ))).IsAddHaarMeasure
    infer_instance
  let : (volume : Measure T).IsAddHaarMeasure := by
    change (Measure.pi (fun _ : Ix => (volume : Measure UnitAddCircle))).IsAddHaarMeasure
    infer_instance
  let a : T →+ T := AddMonoidHom.mk' r.act (by
    intro x y
    funext i
    simp only [act, Pi.add_apply]
    split <;> simp [add_comm])
  have ha : Continuous a := r.continuous_act
  have hs : Function.Surjective a := fun x => ⟨r.inv.act x, r.act_inv x⟩
  let := Measure.isAddHaarMeasure_map_of_isFiniteMeasure (volume : Measure T) a ha hs
  refine ⟨ha.measurable, ?_⟩
  change Measure.map a volume = (volume : Measure T)
  apply Eq.trans _ (Measure.addHaarMeasure_unique (volume : Measure T) ⊤).symm
  apply Eq.trans (Measure.addHaarMeasure_unique (Measure.map a volume) ⊤)
  rw [TopologicalSpace.PositiveCompacts.coe_top, Measure.map_apply ha.measurable MeasurableSet.univ,
    Set.preimage_univ]

/-- Pull back a scalar by the inverse symmetry. -/
def pull (r : Motion) : H →ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢ ℂ r.inv.act r.inv.preserve

theorem pull_ae (r : Motion) (f : H) :
    ∀ᵐ x : T, r.pull f x = f (r.inv.act x) :=
  Lp.coeFn_compMeasurePreserving f r.inv.preserve

@[simp] theorem inv_pull (r : Motion) (f : H) : r.inv.pull (r.pull f) = f := by
  apply Lp.ext
  filter_upwards [r.inv.pull_ae (r.pull f),
    r.preserve.quasiMeasurePreserving.ae (r.pull_ae f)] with x hx hy
  rw [hx, inv_inv, hy, inv_act]

/-- Rotate the vectors while moving their base points. -/
def push (r : Motion) : W →ₗᵢ[ℂ] W where
  toFun v := WithLp.toLp 2 fun i => r.pull (r.act v.ofLp i)
  map_add' := by
    intro v w
    apply PiLp.ext
    intro i
    change r.pull (r.act (v+w).ofLp i) = r.pull (r.act v.ofLp i) + r.pull (r.act w.ofLp i)
    simp only [act]
    split <;> simp [add_comm]
  map_smul' := by
    intro a v
    apply PiLp.ext
    intro i
    change r.pull (r.act (a • v).ofLp i) = a • r.pull (r.act v.ofLp i)
    simp only [act]
    split <;> simp
  norm_map' v := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1
    rw [← Equiv.sum_comp r.p (fun i => ‖v i‖ ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖r.pull (r.act v.ofLp i)‖ ^ 2 = _
    rw [LinearIsometry.norm_map]
    simp only [act]
    split <;> simp

@[simp] theorem push_apply (r : Motion) (v : W) (i : Ix) :
    r.push v i = r.pull (r.act v.ofLp i) := rfl

@[simp] theorem inv_push (r : Motion) (v : W) : r.inv.push (r.push v) = v := by
  apply PiLp.ext
  intro i
  rw [push_apply]
  change r.inv.pull (if r.flip (r.p.symm i) then -(r.push v (r.p.symm i)) else
    r.push v (r.p.symm i)) = _
  simp only [push_apply, act, Equiv.apply_symm_apply]
  split <;> simp

theorem transform_mFourier (r : Motion) (k : Ix → ℤ) (x : T) :
    UnitAddTorus.mFourier (r.act k) (r.act x) = UnitAddTorus.mFourier k x := by
  change ∏ i : Ix, fourier (r.act k i) (r.act x i) = ∏ i : Ix, fourier (k i) (x i)
  rw [← Equiv.prod_comp r.p (fun i => fourier (k i) (x i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [act]
  split <;> simp [fourier_apply]

theorem pull_mode (r : Motion) (k : Ix → ℤ) : r.pull (mode k) = mode (r.act k) := by
  apply Lp.ext
  have hk : ∀ᵐ y : T, mode k y = UnitAddTorus.mFourier k y := UnitAddTorus.coeFn_mFourierLp 2 k
  filter_upwards [r.pull_ae (mode k), r.inv.preserve.quasiMeasurePreserving.ae hk,
    UnitAddTorus.coeFn_mFourierLp 2 (r.act k)] with x hx hy hz
  rw [hx, hy, ← r.transform_mFourier, act_inv]
  exact hz.symm

theorem push_load (r : Motion) (e : Ix → ℂ) : r.push (load e) = load (r.act e) := by
  apply PiLp.ext
  intro i
  have he (u : Ix → ℂ) (j : Ix) : load u j = u j • mode 0 := by
    rw [mode_zero]
    change Lp.constL 2 (volume : Measure T) ℂ (u j) = u j • Lp.constL 2 (volume : Measure T) ℂ 1
    rw [← map_smul, smul_eq_mul, mul_one]
  have hf : r.act (0 : Ix → ℤ) = 0 := by
    funext j
    simp [act]
  rw [push_apply, he]
  simp only [act]
  split <;> simp [he, pull_mode, hf]

theorem push_grad (r : Motion) {v : W} (h : v ∈ G) : r.push v ∈ G := by
  let P := Submodule.span ℂ (Set.range (fun k : Ix → ℤ =>
    (WithLp.toLp 2 fun i => (k i : ℂ) • mode k : W)))
  have hb : (P : Set W) ⊆ r.push ⁻¹' (G : Set W) := by
    intro u hu
    change r.push u ∈ G
    change u ∈ P at hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨k,rfl⟩ := hu
      convert polar_mode_mem (r.act k) using 1
      apply PiLp.ext
      intro i
      rw [push_apply, polar_apply]
      simp only [act]
      split <;> simp [pull_mode]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact G.add_mem hx hy
    | smul c x _ hx => rw [map_smul]; exact G.smul_mem _ hx
  have hc : IsClosed (G : Set W) := Submodule.isClosed_topologicalClosure _
  exact closure_minimal hb (hc.preimage r.push.continuous) h

theorem push_div (r : Motion) {v : W} (h : v ∈ Gᗮ) : r.push v ∈ Gᗮ := by
  rw [Submodule.mem_orthogonal] at h ⊢
  intro u hu
  rw [← r.inv.push.inner_map_map, inv_push]
  exact h _ (r.inv.push_grad hu)

theorem push_ae (r : Motion) (v : W) (i : Ix) :
    ∀ᵐ x : T, r.push v i x = r.act (fun j => v j (r.inv.act x)) i := by
  filter_upwards [r.pull_ae (r.act v.ofLp i),
    r.inv.preserve.quasiMeasurePreserving.ae (Lp.coeFn_neg (v (r.p i)))] with x hx hy
  rw [push_apply, hx]
  simp only [act]
  split
  · exact hy
  · rfl

theorem mean_push (r : Motion) (v : W) : mean (r.push v) = r.act (mean v) := by
  funext i
  unfold mean
  rw [integral_congr_ae (r.push_ae v i)]
  have h := r.inv.preserve.integral_comp r.inv.homeo.measurableEmbedding (v (r.p i))
  rcases Bool.eq_false_or_eq_true (r.flip i) with hf | hf <;> simp [act, hf, integral_neg, h]

/-- The same transformation carries any solution to a solution on the
moved specimen.  The condition on membership may ignore null sets. -/
theorem push_solves (r : Motion) {S S' : Set T} {z : ℂ} {e : Ix → ℂ} {E J : W}
    (h : Solves S z e E J) (hs : ∀ᵐ x : T, r.inv.act x ∈ S ↔ x ∈ S') :
    Solves S' z (r.act e) (r.push E) (r.push J) := by
  refine ⟨?_, r.push_div h.2.1, ?_⟩
  · rw [← r.push_load, ← map_sub]
    exact r.push_grad h.1
  intro i
  filter_upwards [r.push_ae J i, r.push_ae E i, hs,
    r.inv.preserve.quasiMeasurePreserving.ae (h.2.2 (r.p i))] with x hj he hx hl
  rw [hj, he]
  simp only [act]
  split <;> simp [hl, hx]

end Motion
end Milton.P4
