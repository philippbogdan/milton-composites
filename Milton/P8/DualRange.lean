import Milton.P8.DualExists

/-!
Singular complementary energies. The possible means of supported dual
fields are exactly the range of the response. The Moore-Penrose inverse
acts as the inverse there and vanishes on the kernel.
-/

noncomputable section
namespace Milton.P8

open Milton.Elastic MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

variable {d : ℕ} {c : Cell d} {p : Phase} {F H : V d} {z y : Field d}
variable {A D : Tensor d}

theorem dual_kernel_orthogonal (hD : pd D) (hA : response c p D A) (hy : dual c p H y)
    (hF : A F = 0) : ⟪F,H⟫_ℝ = 0 := by
  by_contra h
  let t := (energy c D.inverse y + 1) / (2 * ⟪F,H⟫_ℝ)
  have ht : t * (2 * ⟪F,H⟫_ℝ) = energy c D.inverse y + 1 :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) h)
  have hb := dual_bound hD hA hy (t • F)
  rw [v_inner_smul_left, quad_smul_vec, quad, hF, inner_zero_right] at hb
  linarith

theorem orthogonal_range_iff (hA : selfAdj A) (F : V d) :
    F ∈ (LinearMap.range A.toLinearMap)ᗮ ↔ A F = 0 := by
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h
    apply ext_inner_left ℝ
    intro H
    rw [hA H F, inner_zero_right]
    exact h (A H) ⟨H,rfl⟩
  · intro h H hH
    obtain ⟨x,rfl⟩ := hH
    change ⟪A x,F⟫_ℝ = 0
    rw [← hA x F,h,inner_zero_right]

theorem dual_iff_range (hD : pd D) (hA : response c p D A) (H : V d) :
    (∃ y, dual c p H y) ↔ H ∈ LinearMap.range A.toLinearMap := by
  constructor
  · rintro ⟨y,hy⟩
    rw [← Submodule.orthogonal_orthogonal (LinearMap.range A.toLinearMap), Submodule.mem_orthogonal]
    exact fun F hF => dual_kernel_orthogonal hD hA hy ((orthogonal_range_iff hA.1 F).mp hF)
  · rintro ⟨F,rfl⟩
    obtain ⟨y,hy,_⟩ := dual_exists hD hA F
    exact ⟨y,hy⟩

theorem dual_least (hD : pd D) (hA : response c p D A) (F : V d) :
    IsLeast {r | ∃ y, dual c p (A F) y ∧ r = energy c D.inverse y} (quad A F) := by
  obtain ⟨y,hy,hq⟩ := dual_exists hD hA F
  refine ⟨⟨y,hy,hq.symm⟩,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have h := dual_bound hD hA hz F
  unfold quad at h ⊢
  linarith

def rangeProject (A : Tensor d) : Tensor d := (LinearMap.range A.toLinearMap).starProjection

theorem rangeProject_mem (A : Tensor d) (x : V d) :
    rangeProject A x ∈ LinearMap.range A.toLinearMap :=
  (LinearMap.range A.toLinearMap).starProjection_apply_mem x

theorem rangeProject_eq {x : V d} (h : x ∈ LinearMap.range A.toLinearMap) :
    rangeProject A x = x := Submodule.starProjection_eq_self_iff.mpr h

theorem rangeProject_apply (A : Tensor d) (x : V d) : rangeProject A (A x) = A x :=
  rangeProject_eq (A := A) ⟨x,rfl⟩

theorem rangeProject_apply_eq_zero (hA : selfAdj A) (x : V d) :
    rangeProject A x = 0 ↔ A x = 0 :=
  ((LinearMap.range A.toLinearMap).starProjection_apply_eq_zero_iff).trans
    (orthogonal_range_iff hA x)

theorem apply_rangeProject (hA : selfAdj A) (x : V d) :
    A (rangeProject A x) = A x := by
  have h := (orthogonal_range_iff hA (x - rangeProject A x)).mp
    (Submodule.sub_starProjection_mem_orthogonal x)
  rw [map_sub, sub_eq_zero] at h
  exact h.symm

/-- Complete the law by the identity on the kernel. -/
def kernelExtension (A : Tensor d) : Tensor d :=
  A + (ContinuousLinearMap.id ℝ _ - rangeProject A)

theorem kernelExtension_apply (A : Tensor d) (x : V d) :
    kernelExtension A x = A x + (x - rangeProject A x) := rfl

theorem kernelExtension_bijective (hA : selfAdj A) : Function.Bijective (kernelExtension A) := by
  have hi : Function.Injective (kernelExtension A) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    rw [kernelExtension_apply] at hx
    have hp := congrArg (rangeProject A) hx
    rw [map_add, map_sub, rangeProject_apply, rangeProject_eq (rangeProject_mem A x),
      sub_self, add_zero, map_zero] at hp
    rw [hp, zero_add, (rangeProject_apply_eq_zero hA x).mpr hp, sub_zero] at hx
    exact hx
  exact ⟨hi,(LinearMap.injective_iff_surjective
    (f := (kernelExtension A).toLinearMap)).mp hi⟩

def dagger (A : Tensor d) : Tensor d := (kernelExtension A).inverse.comp (rangeProject A)

theorem dagger_apply (hA : selfAdj A) (x : V d) :
    dagger A (A x) = rangeProject A x := by
  let L := kernelExtension A
  let e := (LinearEquiv.ofBijective L.toLinearMap
    (kernelExtension_bijective hA)).toContinuousLinearEquiv
  have he : e (rangeProject A x) = A x := by
    change kernelExtension A (rangeProject A x) = A x
    rw [kernelExtension_apply, apply_rangeProject hA, rangeProject_eq (rangeProject_mem A x),
      sub_self, add_zero]
  change e.toContinuousLinearMap.inverse (rangeProject A (A x)) = _
  rw [rangeProject_apply, ← he, ContinuousLinearMap.inverse_equiv]
  exact e.symm_apply_apply _

theorem apply_dagger (hA : selfAdj A) (x : V d) :
    A (dagger A x) = rangeProject A x := by
  have he : dagger A (rangeProject A x) = dagger A x := by
    unfold dagger
    rw [ContinuousLinearMap.comp_apply,rangeProject_eq (rangeProject_mem A x)]
    rfl
  rw [← he]
  obtain ⟨u,hu⟩ := rangeProject_mem A x
  change A u = rangeProject A x at hu
  rw [← hu, dagger_apply hA, apply_rangeProject hA]

theorem dagger_on_kernel (hA : selfAdj A) {x : V d} (hx : A x = 0) : dagger A x = 0 := by
  unfold dagger
  rw [ContinuousLinearMap.comp_apply, (rangeProject_apply_eq_zero hA x).mpr hx, map_zero]

theorem dagger_on_range (hA : selfAdj A) (hH : H ∈ LinearMap.range A.toLinearMap) :
    A (dagger A H) = H := (apply_dagger hA H).trans (rangeProject_eq hH)

theorem dagger_mem_range (hA : selfAdj A) (x : V d) :
    dagger A x ∈ LinearMap.range A.toLinearMap := by
  have h : dagger A (A (dagger A x)) = dagger A x := by
    rw [apply_dagger hA]
    unfold dagger
    rw [ContinuousLinearMap.comp_apply,rangeProject_eq (rangeProject_mem A x)]
    rfl
  rw [dagger_apply hA] at h
  exact Submodule.starProjection_eq_self_iff.mp h

theorem rangeProject_inner {x : V d} (hx : x ∈ LinearMap.range A.toLinearMap) (y : V d) :
    ⟪x, y⟫_ℝ = ⟪x, rangeProject A y⟫_ℝ := by
  have h : y - rangeProject A y ∈ (LinearMap.range A.toLinearMap)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal y
  have he := ((LinearMap.range A.toLinearMap).mem_orthogonal _).mp h _ hx
  rw [inner_sub_right, sub_eq_zero] at he
  exact he

theorem dagger_selfAdj (hA : selfAdj A) : selfAdj (dagger A) := by
  intro x y
  rw [real_inner_comm (dagger A y), rangeProject_inner (dagger_mem_range hA y) x,
    rangeProject_inner (dagger_mem_range hA x) y, ← apply_dagger hA x, ← apply_dagger hA y,
    mixed_comm hA]

theorem dagger_psd (hA : psd A) : psd (dagger A) := by
  refine ⟨dagger_selfAdj hA.1,fun x => ?_⟩
  rw [quad,real_inner_comm,rangeProject_inner (dagger_mem_range hA.1 x) x,
    ← apply_dagger hA.1]
  exact hA.2 _

theorem dagger_eq_inverse (hA : pd A) : dagger A = A.inverse := by
  apply ContinuousLinearMap.ext
  intro x
  apply pd_injective hA
  rw [apply_inverse hA,apply_dagger hA.1]
  exact rangeProject_eq ((pd_bijective hA).2 x)

theorem dual_least_dagger (hD : pd D) (hA : response c p D A)
    (hH : H ∈ LinearMap.range A.toLinearMap) :
    IsLeast {r | ∃ y, dual c p H y ∧ r = energy c D.inverse y} (quad (dagger A) H) := by
  have h := dual_least hD hA (dagger A H)
  rw [quad,dagger_on_range hA.1 hH,real_inner_comm] at h
  exact h

end Milton.P8
