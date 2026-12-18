import Milton.P8.SlabFrequency
import Milton.P8.DualExists
import Milton.P8.Endpoints
import Milton.P8.Stationary

/-!
The exact primal and dual slab fields. Their oscillations have
complementary jump constraints and zero mean. The work characterization
puts both fields in the original periodic cell problem.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set Filter
open scoped InnerProductSpace

variable {d : ℕ} {c : Cell d} {L : Lattice d} {p : Phase} {n : X d}
variable {i : Fin d} {t : ℝ} {j F : V d} {A B U : Tensor d}

theorem jump_other (p : Phase) (n : X d) : jump p.other n = (jump p n)ᗮ :=
  (jump_orthogonal p n).symm

def slabField (L : Lattice d) (i : Fin d) (t : ℝ) (F j : V d) : Field d :=
  fun x => F + slabProfile L i t x • j

theorem slabField_left (ht1 : t ≤ 1) {x : X d} (hx : x ∈ slabRegion L i 0 t)
    (F j : V d) : slabField L i t F j x = F + (1-t) • j := by
  rw [slabField,slabProfile_left ht1 hx]

theorem slabField_right (ht : 0 ≤ t) {x : X d} (hx : x ∈ slabRegion L i t 1)
    (F j : V d) : slabField L i t F j x = F - t • j := by
  rw [slabField,slabProfile_right ht hx,neg_smul,sub_eq_add_neg]

theorem slabProfile_lp_vec (c : Cell d) (i : Fin d) (ht1 : t ≤ 1) (j : V d) :
    MemLp (fun x => slabProfile c.lattice i t x • j) 2 c.avg :=
  memLp_clm (slabProfile_lp c i ht1) ((ContinuousLinearMap.id ℝ ℝ).smulRight j)

theorem slabField_mean (c : Cell d) (i : Fin d) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (F j : V d) : atMean c F (slabField c.lattice i t F j) := by
  have hm := slabProfile_lp_vec c i ht1 j
  refine ⟨?_, (memLp_const F).add hm, ?_⟩
  · intro k x
    simp only [slabField,slabProfile_periodic _ _ _ k x]
  · unfold slabField
    rw [integral_add (integrable_const F) (hm.integrable (by norm_num)), integral_const,
      integral_smul_const, slabProfile_mean c i ht ht1, zero_smul, add_zero]
    simp

theorem slabField_primal (c : Cell d) (hL : ∀ x, c.lattice.symm x i = ∑ l, n l * x l)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (F : V d) (hj : j ∈ jump p n) :
    primal c p F (slabField c.lattice i t F j) := by
  have h : primal c p.other.other F (slabField c.lattice i t F j) := by
    apply dual_characterization c p.other (slabField_mean c i ht ht1 F j)
    intro z hz
    have hw := work (primal_const c p F) hz
    rw [inner_zero_right] at hw
    have hw' := slabProfile_orthogonal hL ht ht1 hz hj
    have hm := (primal_atMean hz).2.1
    have h1 := integrable_inner (memLp_const F) hm
    have h2 := integrable_inner (slabProfile_lp_vec c i ht1 j) hm
    calc
      _ = ∫ x, ⟪F,z x⟫_ℝ + ⟪slabProfile c.lattice i t x • j, z x⟫_ℝ ∂c.avg := by
        apply integral_congr_ae
        filter_upwards with x
        rw [real_inner_comm,slabField,inner_add_left]
      _ = 0 := by
        rw [integral_add h1 h2,hw,zero_add]
        simp only [v_inner_smul_left]
        exact hw'
  cases p <;> exact h

theorem slabField_energy (L : Lattice d) (i : Fin d) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (D : Tensor d) (F j : V d) :
    energy (fullCell L) D (slabField L i t F j) =
      t * quad D (F + (1-t) • j) + (1-t) * quad D (F - t • j) := by
  let a := quad D (F + (1-t) • j)
  let b := quad D (F - t • j)
  have hi := (slabProfile_lp (fullCell L) i ht1).integrable (by norm_num)
  have hm := slabProfile_mean (fullCell L) i ht ht1
  change (∫ x in univ, quad D (slabField L i t F j x) ∂(fullCell L).avg) = t*a+(1-t)*b
  rw [Measure.restrict_univ]
  calc
    _ = ∫ x, slabProfile L i t x * (a-b) + (t*a+(1-t)*b) ∂(fullCell L).avg := by
      apply integral_congr_ae
      filter_upwards with x
      unfold slabField slabProfile
      split
      · change a = (1-t)*(a-b)+(t*a+(1-t)*b)
        ring
      · rw [zero_sub, neg_smul, ← sub_eq_add_neg]
        change b = -t*(a-b)+(t*a+(1-t)*b)
        ring
    _ = _ := by
      change (∫ x, slabProfile (fullCell L).lattice i t x * (a-b) + (t*a+(1-t)*b)
        ∂(fullCell L).avg) = _
      rw [integral_add (hi.mul_const _) (integrable_const _), integral_mul_const, hm,
        integral_const, zero_mul, zero_add]
      simp

theorem layerStationary.dual_jumps (h : layerStationary (jump p n) A B U t F j) :
    ∃ k ∈ jump p.other n, U F + (1-t) • k = A (F + (1-t) • j) ∧
      U F - t • k = B (F - t • j) := by
  refine ⟨_,(jump_other p n).symm ▸ h.2.1,?_,?_⟩
  all_goals
    simp only [← h.2.2, smul_sub, sub_smul, one_smul]
    abel

end Milton.P8
