import Milton.P9.MotionPatch

/-! The solid pieces admit one open periodic neighborhood on which
all compatible translations are exact rigid motions. The full position
increment is w(x) + E x and the corrector w is smooth and periodic. -/

noncomputable section
namespace Milton.P9
open Milton.Elastic Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {ι : Type}

def linearPart (E : V d) (x : X d) : X d :=
  fun j => ∑ k, E.val (j,k) * x k

def compatibleMotion (L : Lattice d) (K : ι → Set (X d))
    (E : V d) (Y : ι → X d) : Prop :=
  ∀ i j, ∀ x ∈ K i, ∀ n : Fin d → ℤ, x + L (fun k => ↑(n k)) ∈ K j →
    Y j = Y i + linearPart E (L (fun k => ↑(n k)))

namespace Motion

def gradientMap (E : V d) : X d →L[ℝ] X d :=
  LinearMap.toContinuousLinearMap {
    toFun := linearPart E
    map_add' := by
      intro x y
      funext i
      simp [linearPart,mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro a x
      funext i
      simp [linearPart,Finset.mul_sum,mul_left_comm]
  }

theorem gradientMap_basis (E : V d) (i j : Fin d) :
    gradientMap E (Pi.single j 1) i = E.val (i,j) := by
  change (∑ k, E.val (i,k) * (Pi.single j (1:ℝ) : X d) k) = _
  simp [Pi.single_apply]

theorem strain_zero {E : V d} {w : X d → X d} {x Y : X d}
    (h : w =ᶠ[𝓝 x] fun y => Y - gradientMap E y) :
    trialStrain E w x = 0 := by
  have hf : HasFDerivAt (fun y => Y - gradientMap E y) (-gradientMap E) x :=
    (gradientMap E).hasFDerivAt.const_sub Y
  have hj : sym (jac w x) = -E := by
    apply Subtype.ext
    apply PiLp.ext
    rintro ⟨i,j⟩
    change (fderiv ℝ w x (Pi.single j 1) i + fderiv ℝ w x (Pi.single i 1) j)/2 =
      -(E.val (i,j))
    rw [h.fderiv_eq,hf.fderiv]
    change (-gradientMap E (Pi.single j 1) i + -gradientMap E (Pi.single i 1) j)/2 = _
    rw [gradientMap_basis,gradientMap_basis,E.property j i]
    ring
  rw [trialStrain,hj,add_neg_cancel]

end Motion

theorem rigid_motion [Fintype ι] (L : Lattice d) (K : ι → Set (X d))
    (hc : ∀ i, IsCompact (K i)) :
    ∃ U : Set (X d), IsOpen U ∧ periodic L (fun x => x ∈ U) ∧
      (∀ i, K i ⊆ U) ∧ ∀ (E : V d) (Y : ι → X d), compatibleMotion L K E Y →
      ∃ w : X d → X d, ContDiff ℝ ∞ w ∧ periodic L w ∧
        (∀ x ∈ U, trialStrain E w x = 0) ∧
        ∀ i, ∀ x ∈ K i, w x + linearPart E x = Y i := by
  let M := {m : V d × (ι → X d) // compatibleMotion L K m.1 m.2}
  let f := fun (m : M) (i : ι) (x : X d) => m.val.2 i - Motion.gradientMap m.val.1 x
  have hf (m : M) (i : ι) : ContDiff ℝ ∞ (f m i) :=
    contDiff_const.sub (Motion.gradientMap _).contDiff
  have ho : Motion.Compatible L K f := by
    intro i j x hx n hn y m
    have he : m.val.2 j = m.val.2 i + Motion.gradientMap m.val.1 (L (fun k => ↑(n k))) :=
      m.property i j x hx n hn
    simp only [f,he,map_add,add_sub_add_right_eq_sub]
  obtain ⟨w,hw⟩ := Motion.prescribe hc hf ho
  let S := {x : X d | ∀ m : M, trialStrain m.val.1 (w m) x = 0}
  let U := orbit L (interior S)
  refine ⟨U,orbit_open isOpen_interior,orbit_per _ _,?_,?_⟩
  · intro i x hx
    let T := {z : X d | ∀ m : M, w m z = f m i z}
    have hj : x ∈ interior T := mem_interior_iff_mem_nhds.mpr
      (hw.near i (Finset.mem_univ _) x hx)
    have hs : interior T ⊆ S := by
      intro z hz m
      apply Motion.strain_zero (Y := m.val.2 i)
      filter_upwards [mem_interior_iff_mem_nhds.mp hz] with y hy
      exact hy m
    exact subset_orbit L _ (interior_maximal hs isOpen_interior hj)
  · intro E Y hY
    let m : M := ⟨(E,Y),hY⟩
    refine ⟨w m,hw.smooth m,hw.per m,?_,?_⟩
    · rintro x ⟨n,hn⟩
      have h : trialStrain E (w m) (x + L (fun k => ↑(n k))) = 0 := interior_subset hn m
      unfold trialStrain at h ⊢
      rwa [periodic_jac ((hw.smooth m).of_le (by simp)) (hw.per m) n x] at h
    · intro i x hx
      have h : w m x = Y i - linearPart E x :=
        (hw.near i (Finset.mem_univ _) x hx).self_of_nhds m
      rw [h,sub_add_cancel]

end Milton.P9
