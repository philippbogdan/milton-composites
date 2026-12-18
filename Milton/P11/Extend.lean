import Milton.P11.Faces

/-! Smooth periodic extension by exact agreement in a neighborhood of every face. -/
noncomputable section
namespace Milton.P11
open Milton.Elastic Set Filter
open scoped Topology ContDiff

abbrev Index := Fin 2 → ℤ
def shift (m : Index) := tri (fun i => ↑(m i))

@[simp] theorem shift_zero : shift 0 = 0 := by simp [shift]; rfl
theorem shift_add (m n : Index) : shift (m+n) = shift m + shift n := by
  simp only [shift, ← map_add, Pi.add_apply, Int.cast_add]
  rfl
theorem shift_sub (m n : Index) : shift (m-n) = shift m - shift n := by
  simp only [shift, ← map_sub, Pi.sub_apply, Int.cast_sub]
  rfl

theorem sh_0 (m : Index) : shift m 0 = 2 * ↑(m 0) + ↑(m 1) := rfl
theorem sh_1 (m : Index) : shift m 1 = Real.sqrt 3 * ↑(m 1) := rfl

theorem vert_sub_shift (z : X 2) (n : Index) :
    vert (z - shift n) = vert z - 3*↑(n 1) := by
  simp only [vert, Pi.sub_apply, sh_1, mul_sub, ← mul_assoc, ← sq, sqrt3_sq]

theorem horiz_sub_shift (z : X 2) (n : Index) :
    horiz (z - shift n) = horiz z - (2*↑(n 0) + ↑(n 1)) := rfl

theorem closed_hex : IsClosed hex :=
  (isClosed_le (by fun_prop : Continuous (fun z : X 2 => |z 0|)) continuous_const).inter
    (isClosed_le (by fun_prop : Continuous (fun z : X 2 => |z 0|+|Real.sqrt 3*z 1|))
      continuous_const)

private theorem nearest (x : ℝ) : ∃ m : ℤ, |x-↑m| ≤ 1/2 := by
  refine ⟨⌊x+1/2⌋, abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [Int.floor_le (x+1/2)]
  · linarith [Int.lt_floor_add_one (x+1/2)]

private theorem folded (z : X 2) (hx : |horiz z| ≤ 1) (hy : |vert z| ≤ 3/2) :
    ∃ m : Index, z - shift m ∈ hex := by
  by_cases h : |horiz z| + |vert z| ≤ 2
  · exact ⟨0,by rw [shift_zero, sub_zero]; exact ⟨hx,h⟩⟩
  have h' := lt_of_not_ge h
  have h₁ : (1:ℝ) < |vert z| := by linarith
  have lift (m : Index) (h : |horiz z - (2*↑(m 0)+↑(m 1))| = 1-|horiz z|)
      (k : |vert z - 3*↑(m 1)| = 3-|vert z|) : z - shift m ∈ hex := by
    change |horiz (z - shift m)| ≤ 1 ∧ |horiz (z-shift m)| + |vert (z-shift m)| ≤ 2
    rw [vert_sub_shift, horiz_sub_shift, h, k]
    constructor <;> linarith [abs_nonneg (horiz z)]
  rcases le_total 0 (horiz z) with hx'|hx' <;> rcases le_total 0 (vert z) with hy'|hy'
  · rw [abs_of_nonneg hx'] at hx
    rw [abs_of_nonneg hy'] at hy
    refine ⟨![0,1], lift _ ?_ ?_⟩ <;> norm_num <;>
      rw [abs_of_nonpos (by linarith)] <;> simp [abs_of_nonneg hx', abs_of_nonneg hy']
  · rw [abs_of_nonneg hx'] at hx
    rw [abs_of_nonpos hy'] at hy
    refine ⟨![1,-1], lift _ ?_ ?_⟩ <;> norm_num
    · rw [abs_of_nonpos (by linarith),abs_of_nonneg hx']; ring
    · rw [abs_of_nonneg (by linarith),abs_of_nonpos hy']; ring
  · rw [abs_of_nonpos hx'] at hx
    rw [abs_of_nonneg hy'] at hy
    refine ⟨![-1,1], lift _ ?_ ?_⟩ <;> norm_num
    · rw [abs_of_nonneg (by linarith),abs_of_nonpos hx']; ring
    · rw [abs_of_nonpos (by linarith),abs_of_nonneg hy']; ring
  · rw [abs_of_nonpos hx'] at hx
    rw [abs_of_nonpos hy'] at hy
    refine ⟨![0,-1], lift _ ?_ ?_⟩ <;> norm_num
    · rw [abs_of_nonneg (by linarith),abs_of_nonpos hx']; ring
    · rw [abs_of_nonneg (by linarith),abs_of_nonpos hy']; ring

theorem cover_hex (z : X 2) : ∃ m : Index, z - shift m ∈ hex := by
  obtain ⟨n,hn⟩ := nearest (vert z/3)
  obtain ⟨k,hk⟩ := nearest ((horiz z - ↑n)/2)
  let m : Index := ![k,n]
  have hx : |horiz (z - shift m)| ≤ 1 := by
    rw [horiz_sub_shift, abs_le]
    change -(1:ℝ) ≤ horiz z - (2*↑k + ↑n) ∧ horiz z - (2*↑k + ↑n) ≤ 1
    rw [abs_le] at hk
    constructor <;> linarith
  have hy : |vert (z - shift m)| ≤ 3/2 := by
    rw [vert_sub_shift, abs_le]
    change -(3/2:ℝ) ≤ vert z - 3*↑n ∧ vert z - 3*↑n ≤ 3/2
    rw [abs_le] at hn
    constructor <;> linarith
  obtain ⟨m',hm'⟩ := folded _ hx hy
  exact ⟨m+m',by rw [shift_add, ← sub_sub]; exact hm'⟩

/-- Only adjacent translates can meet a given closed hexagon. -/
theorem overlap_hex {z : X 2} (hz : z ∈ hex) (m : Index) (hm : z - shift m ∈ hex) :
    shift m = 0 ∨ ∃ e, shift m = across e ∧ distFace e z = 0 := by
  have hv : |vert z| ≤ 2 := by
    change |horiz z| ≤ 1 ∧ |horiz z|+|vert z| ≤ 2 at hz
    linarith [abs_nonneg (horiz z)]
  have hv' : |vert (z-shift m)| ≤ 2 := by
    change |horiz (z-shift m)| ≤ 1 ∧ |horiz (z-shift m)|+|vert (z-shift m)| ≤ 2 at hm
    linarith [abs_nonneg (horiz (z-shift m))]
  have hu : |horiz z| ≤ 1 := hz.1
  have hu' : |horiz (z-shift m)| ≤ 1 := hm.1
  rw [vert_sub_shift] at hv'
  rw [horiz_sub_shift] at hu'
  rw [abs_le] at hu hv hu' hv'
  have hv₁ : -2 < m 1 ∧ m 1 < 2 := by
    exact_mod_cast (show -(2:ℝ) < ↑(m 1) ∧ ↑(m 1) < (2:ℝ) by constructor <;> linarith)
  have hu₁ : -2 ≤ 2*m 0 + m 1 ∧ 2*m 0 + m 1 ≤ 2 := by
    exact_mod_cast (show -(2:ℝ) ≤ 2*↑(m 0) + ↑(m 1) ∧ 2*↑(m 0) + ↑(m 1) ≤ (2:ℝ) by
      constructor <;> linarith)
  have neighbors : (m 0=0 ∧ m 1=0) ∨ (m 0=1 ∧ m 1=0) ∨ (m 0= -1 ∧ m 1=0) ∨
      (m 0= -1 ∧ m 1=1) ∨ (m 0=1 ∧ m 1= -1) ∨ (m 0=0 ∧ m 1= -1) ∨
      (m 0=0 ∧ m 1=1) := by omega
  have side (e : Face) (he : shift m = across e) : shift m = 0 ∨
      ∃ e, shift m = across e ∧ distFace e z = 0 := by
    have h := distFace_nonpos hm (flipFace e)
    rw [he, distFace_across] at h
    exact Or.inr ⟨e,he,le_antisymm (distFace_nonpos hz e) (neg_nonpos.mp h)⟩
  rcases neighbors with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩
  · left
    ext i
    fin_cases i <;> norm_num [shift,tri_apply,h,k]
  · apply side (0,true)
    ext i
    fin_cases i <;> norm_num [shift,tri_apply,h,k,across,normal,ca,da,dir]
  · apply side (0,false)
    ext i
    fin_cases i <;> norm_num [shift,tri_apply,h,k,across,normal,ca,da,dir]
  · apply side (1,true)
    ext i
    fin_cases i <;> norm_num [shift,tri_apply,h,k,across,normal,ca,da,dir]
    ring
  · apply side (1,false)
    ext i
    fin_cases i <;> norm_num [shift,tri_apply,h,k,across,normal,ca,da,dir]
    ring
  · apply side (2,true)
    ext i
    fin_cases i <;> norm_num [shift,tri_apply,h,k,across,normal,ca,da,dir]
    ring
  · apply side (2,false)
    ext i
    fin_cases i <;> norm_num [shift,tri_apply,h,k,across,normal,ca,da,dir]
    ring

def representativeIndex (z : X 2) := Classical.choose (cover_hex z)

theorem inside_hex (z : X 2) : z - shift (representativeIndex z) ∈ hex :=
  Classical.choose_spec (cover_hex z)

private theorem close_indices {z : X 2} (hz : z ∈ hex) :
    ∀ᶠ x in 𝓝 z, representativeIndex x ∈ Icc (fun _ => -3) (fun _ => 3) := by
  have h₀ : |horiz z| < 2 := lt_of_le_of_lt hz.1 one_lt_two
  have h₁ : |vert z| < 3 := by
    change |horiz z| ≤ 1 ∧ |horiz z|+|vert z| ≤ 2 at hz
    linarith [abs_nonneg (horiz z)]
  have hx : Continuous (fun t => |horiz t|) := by unfold horiz; fun_prop
  have hy : Continuous (fun t => |vert t|) := by unfold vert; fun_prop
  filter_upwards [(hx.tendsto z).eventually (gt_mem_nhds h₀),
    (hy.tendsto z).eventually (gt_mem_nhds h₁)] with x h₁ h₂
  change |horiz x| < 2 at h₁
  change |vert x| < 3 at h₂
  let m := representativeIndex x
  have h : |horiz (x-shift m)| ≤ 1 ∧ |horiz (x-shift m)| + |vert (x-shift m)| ≤ 2 :=
    inside_hex x
  rw [horiz_sub_shift, vert_sub_shift] at h
  have h₃ : |vert x-3*↑(m 1)| ≤ 2 := by
    linarith [abs_nonneg (horiz x - (2*↑(m 0)+↑(m 1)))]
  obtain ⟨h₄,_⟩ := h
  rw [abs_le] at h₃ h₄
  rw [abs_lt] at h₁ h₂
  have hk (i : Fin 2) : -(3:ℤ) ≤ m i ∧ m i ≤ 3 := by
    have hb : -(3:ℝ) ≤ ↑(m i) ∧ ↑(m i) ≤ (3:ℝ) := by
      fin_cases i
      · change -(3:ℝ) ≤ ↑(m 0) ∧ ↑(m 0) ≤ (3:ℝ)
        constructor <;> linarith
      · change -(3:ℝ) ≤ ↑(m 1) ∧ ↑(m 1) ≤ (3:ℝ)
        constructor <;> linarith
    exact_mod_cast hb
  exact ⟨fun i => (hk i).1, fun i => (hk i).2⟩

variable {E : Type*} {f : X 2 → E}

def Fits (f : X 2 → E) : Prop :=
  ∀ (e : Face) (z : X 2), z ∈ hex → distFace e z = 0 →
    ∀ᶠ x in 𝓝 z, f x = f (x - across e)

def extend (f : X 2 → E) (x : X 2) := f (x - shift (representativeIndex x))

theorem Fits.local_shift (hf : Fits f) (m : Index) {z : X 2}
    (hz : z ∈ hex) (hm : z - shift m ∈ hex) :
    ∀ᶠ x in 𝓝 z, f x = f (x - shift m) := by
  rcases overlap_hex hz m hm with h|⟨e,h,he⟩
  · simp [h]
  · rw [h]
    exact hf e z hz he

theorem Fits.germ (hf : Fits f) {z : X 2} (hz : z ∈ hex) :
    extend f =ᶠ[𝓝 z] f := by
  have h (m : Index) : ∀ᶠ x in 𝓝 z, x - shift m ∈ hex → f x = f (x-shift m) := by
    by_cases hm : z - shift m ∈ hex
    · exact (hf.local_shift m hz hm).mono fun _ hx _ => hx
    · have hh : Continuous (fun x : X 2 => x - shift m) := by fun_prop
      filter_upwards [(hh.tendsto z).eventually (closed_hex.compl_mem_nhds hm)]
        with x hx h'
      exact (hx h').elim
  let I := Icc (fun _ => -3 : Index) (fun _ => 3)
  have hI : I.Finite := by
    unfold I
    rw [← pi_univ_Icc]
    exact Set.Finite.pi (fun _ => finite_Icc _ _)
  have hall : ∀ᶠ x in 𝓝 z, ∀ m ∈ I, x - shift m ∈ hex → f x = f (x - shift m) :=
    hI.eventually_all.mpr (fun m _ => h m)
  filter_upwards [hall, close_indices hz] with x hx hi
  exact (hx _ hi (inside_hex x)).symm

theorem Fits.periodic (hf : Fits f) : Elastic.periodic tri (extend f) := by
  intro n x
  change extend f (x + shift n) = extend f x
  let m := representativeIndex (x + shift n)
  let k := representativeIndex x
  have he : x + shift n - shift m = x - shift k - shift (m - n - k) := by
    rw [shift_sub, shift_sub]
    abel
  change f (x + shift n - shift m) = f (x - shift k)
  have hx : x + shift n - shift m ∈ hex := inside_hex _
  rw [he] at hx ⊢
  exact (hf.local_shift _ (inside_hex x) hx).self_of_nhds.symm

theorem period_sub (hp : Elastic.periodic tri f) (m : Index) (x : X 2) :
    f (x - shift m) = f x := by
  have h : f (x - shift m + shift m) = f (x - shift m) := hp m _
  rwa [sub_add_cancel, eq_comm] at h

theorem Fits.smooth [NormedAddCommGroup E] [NormedSpace ℝ E] (hf : Fits f)
    (hs : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (extend f) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  let m := representativeIndex z
  let g := fun x : X 2 => x - shift m
  have hg : ContDiff ℝ ∞ g := by unfold g; fun_prop
  have he := (hg.continuous.tendsto z).eventually (hf.germ (inside_hex z))
  apply (hs.comp hg).contDiffAt.congr_of_eventuallyEq
  filter_upwards [he] with x hx
  exact (period_sub hf.periodic m x).symm.trans hx

end Milton.P11
