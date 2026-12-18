import Milton.P8.RigidGrid
import Milton.P8.RigidBodies

/-!
Closed periodic unions of rigid bodies and their open neighborhoods
in the scaled lattice coordinates. Regularity of the union uses only
compactness modulo the integer lattice and null frontiers.
-/

noncomputable section
namespace Milton.P8.Rigid
open Milton.Elastic Set MeasureTheory Filter Topology Metric
open scoped Pointwise

variable {d k N : ℕ} {S T : Set (X d)} {a x : X d}

@[simp] theorem periodVec_zero (N : ℕ) : periodVec N (0 : Fin d → ℤ) = 0 := by
  ext i
  simp [periodVec]

theorem periodVec_add (N : ℕ) (z w : Fin d → ℤ) :
    periodVec N (z+w) = periodVec N z + periodVec N w := by
  ext i
  simp [periodVec,mul_add]

theorem periodVec_sub (N : ℕ) (z w : Fin d → ℤ) :
    periodVec N (z-w) = periodVec N z - periodVec N w := by
  ext i
  simp [periodVec,mul_sub]

theorem periodVec_closed (N : ℕ) :
    IsClosed (range (periodVec N : (Fin d → ℤ) → X d)) := by
  have he : range (periodVec N : (Fin d → ℤ) → X d) =
      (N:ℝ) • (⋂ i : Fin d, (fun x : X d => x i) ⁻¹' range (Int.cast : ℤ → ℝ)) := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨(fun i => (z i:ℝ)),mem_iInter.mpr fun i => ⟨z i,rfl⟩,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      have h : ∀ i, ∃ z : ℤ, (z:ℝ) = y i := fun i => mem_iInter.mp hy i
      choose z hz using h
      exact ⟨z,by unfold periodVec; rw [show (fun i => (z i:ℝ)) = y from funext hz]⟩
  rw [he]
  exact IsClosed.smul₀ _ (isClosed_iInter fun i =>
    Int.isClosedEmbedding_coe_real.isClosed_range.preimage (continuous_apply i))

def orbit (N : ℕ) (a : X d) (S : Set (X d)) : Set (X d) :=
  ⋃ z : Fin d → ℤ, (fun x => x - (a + periodVec N z)) ⁻¹' S

theorem orbit_closed (N : ℕ) (a : X d) (hc : IsCompact S) : IsClosed (orbit N a S) := by
  have he : orbit N a S =
      (fun y => y+a) '' S + range (periodVec N : (Fin d → ℤ) → X d) := by
    ext x
    constructor
    · intro h
      obtain ⟨z,hz⟩ := mem_iUnion.mp h
      exact ⟨_,⟨x-(a + periodVec N z),hz,rfl⟩,_,⟨z,rfl⟩,by simp only [add_assoc,sub_add_cancel]⟩
    · rintro ⟨_,⟨y,hy,rfl⟩,_,⟨z,rfl⟩,rfl⟩
      apply mem_iUnion.mpr
      exact ⟨z,by simp only [mem_preimage,add_assoc,add_sub_cancel_right,hy]⟩
  rw [he]
  exact (periodVec_closed N).add_left_of_isCompact (hc.image (continuous_id.add continuous_const))

theorem shift_regular (a : X d) (hr : volume (frontier S) = 0) :
    volume (frontier ((fun x => x-a) ⁻¹' S)) = 0 := by
  change volume (frontier ((Homeomorph.subRight a) ⁻¹' S)) = 0
  rw [← Homeomorph.preimage_frontier]
  exact (measurePreserving_sub_right volume a).quasiMeasurePreserving.preimage_null hr

theorem orbit_regular (N : ℕ) (a : X d) (hc : IsCompact S) (hr : volume (frontier S) = 0) :
    volume (frontier (orbit N a S)) = 0 :=
  regular_iUnion_of_closed (orbit_closed N a hc) fun _ => shift_regular _ hr

def OnGrid {α : Type*} (N : ℕ) (f : X d → α) : Prop :=
  ∀ (z : Fin d → ℤ) (x : X d), f (x + periodVec N z) = f x

theorem orbit_shift (N : ℕ) (a : X d) (S : Set (X d)) :
    OnGrid N (fun x => x ∈ orbit N a S) := by
  intro z x
  simp only [orbit,mem_iUnion,mem_preimage]
  apply propext
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w-z,by rw [periodVec_sub,← add_sub_assoc,sub_sub_eq_add_sub]; exact hw⟩
  · rintro ⟨w,hw⟩
    exact ⟨w+z,by rw [periodVec_add,← add_assoc,add_sub_add_right_eq_sub]; exact hw⟩

theorem union_shift {ι : Sort*} {f : ι → Set (X d)}
    (h : ∀ i, OnGrid N (fun x => x ∈ f i)) : OnGrid N (fun x => x ∈ ⋃ i, f i) := by
  intro z x
  simp only [mem_iUnion,show ∀ i, (x + periodVec N z ∈ f i) = (x ∈ f i) from fun i => h i z x]

def zone (d k N : ℕ) : Set (X d) :=
  ⋃ (h : Fin k) (i : Dir d) (j : Fin N) (z : Fin d → ℤ), ball (start N h i j.val z) 4

theorem zone_open (d k N : ℕ) : IsOpen (zone d k N) :=
  isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_iUnion fun _ => isOpen_ball

theorem zone_shift (d k N : ℕ) : OnGrid N (fun x => x ∈ zone d k N) := by
  apply union_shift
  intro h
  apply union_shift
  intro i
  apply union_shift
  intro j
  have he : (⋃ z : Fin d → ℤ, ball (start N h i j.val z) 4) =
      orbit N (hub d h + (j.val:ℝ) • step i) (ball 0 4) := by
    ext x
    simp [orbit,mem_ball,dist_eq_norm,start]
  rw [he]
  exact orbit_shift _ _ _

theorem zone_regular (d k N : ℕ) [NeZero d] : volume (frontier (zone d k N)) = 0 := by
  let B : Set (X d) :=
    ⋃ (h : Fin k) (i : Dir d) (j : Fin N) (z : Fin d → ℤ), closedBall (start N h i j.val z) 4
  have hc : IsClosed B := by
    apply isClosed_iUnion_of_finite
    intro h
    apply isClosed_iUnion_of_finite
    intro i
    apply isClosed_iUnion_of_finite
    intro j
    have he : (⋃ z : Fin d → ℤ, closedBall (start N h i j.val z) 4) =
        orbit N (hub d h + (j.val:ℝ) • step i) (closedBall 0 4) := by
      ext x
      simp [orbit,mem_closedBall,dist_eq_norm,start]
    rw [he]
    exact orbit_closed _ _ (isCompact_closedBall _ _)
  have hs : closure (zone d k N) ⊆ B := by
    apply closure_minimal _ hc
    exact iUnion_mono fun _ => iUnion_mono fun _ => iUnion_mono fun _ =>
      iUnion_mono fun _ => ball_subset_closedBall
  have hn : volume (⋃ (h : Fin k) (i : Dir d) (j : Fin N) (z : Fin d → ℤ),
      sphere (start N h i j.val z) 4) = 0 :=
    measure_iUnion_null fun _ => measure_iUnion_null fun _ => measure_iUnion_null fun _ =>
      measure_iUnion_null fun _ => Measure.addHaar_sphere _ _ _
  apply measure_mono_null _ hn
  intro x hx
  have hx₁ := hs hx.1
  have hx₂ : x ∉ zone d k N := by simpa only [(zone_open d k N).interior_eq] using hx.2
  simp only [B,mem_iUnion] at hx₁ ⊢
  obtain ⟨h,i,j,z,hx₁⟩ := hx₁
  refine ⟨h,i,j,z,mem_sphere.mpr ((mem_closedBall.mp hx₁).antisymm (not_lt.mp ?_))⟩
  intro hlt
  exact hx₂ (by simp only [zone,mem_iUnion]; exact ⟨h,i,j,z,mem_ball.mpr hlt⟩)

end Milton.P8.Rigid
