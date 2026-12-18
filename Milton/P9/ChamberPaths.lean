import Milton.P9.Casings

/-!
The collar opens through each access port to the common corner.
A first straight path goes to a tile edge in the tangential direction
orthogonal to the offsets. Keep that integer coordinate fixed until all
other coordinates reach the corner, then finish along a second edge.
-/

noncomputable section
namespace Milton.P9.Collar
open Milton.Elastic Set
variable {d M : ℕ} {ι : Type} {t s : Fin d → Fin d} {u : ι → ℝ}
variable {w ρ : ℝ} {x y z : X d} {i : Fin d}

def frameBox (d M : ℕ) (w : ℝ) : Set (X d) :=
  {x | ∀ k, x k ∈ Ioo (8*w) ((M:ℝ) + 8*w)}

def free (t : Fin d → Fin d) (u : ι → ℝ) (w ρ : ℝ) (M : ℕ) : Set (X d) :=
  gap d M w \ ⋃ j : Lane d M ι, casing j.1 (anchor t u j) w ρ

theorem box_convex : Convex ℝ (frameBox d M w) := by
  intro x hx y hy a b ha hb hab i
  exact (convex_Ioo _ _ : Convex ℝ (Ioo (8*w) ((M:ℝ)+8*w))) (hx i) (hy i) ha hb hab

theorem open_free [Fintype ι] : IsOpen (free t u w ρ M) := by
  have hb : IsOpen (frameBox d M w) := by
    simp only [frameBox,ofPred_forall]
    exact isOpen_iInter_of_finite fun _ => isOpen_Ioo.preimage (continuous_apply _)
  have hg : IsOpen (gap d M w) := by
    unfold gap
    rw [ofPred_and,ofPred_exists]
    exact hb.inter (isOpen_iUnion fun i => isOpen_lt (by fun_prop) continuous_const)
  refine hg.sdiff (isClosed_iUnion_of_finite fun j => ?_)
  simp only [casing,ofPred_and,ofPred_forall]
  refine (isClosed_le (by fun_prop) continuous_const).inter ?_
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (by fun_prop) continuous_const

theorem segment_coord (hz : z ∈ segment ℝ x y) {a : ℝ} (hx : x i = a) (hy : y i = a) :
    z i = a := by
  obtain ⟨r,s,-,-,hrs,rfl⟩ := hz
  simp only [Pi.add_apply,Pi.smul_apply,hx,hy,← add_smul,hrs,one_smul]

theorem segment_upper (hz : z ∈ segment ℝ x y) (hle : x i ≤ y i) :
    z i ∈ Icc (x i) (y i) := by
  obtain ⟨r,s,hr,hs,hrs,rfl⟩ := hz
  exact (convex_Icc (x i) (y i)) (left_mem_Icc.mpr hle)
    (right_mem_Icc.mpr hle) hr hs hrs

theorem row_clear {m n : ℕ} {r x : ℝ} (hr : 0 < r) (hr' : r < 1/32)
    (hx : x ∈ Icc ((m:ℝ)+1/2+2*r) ((m:ℝ)+1)) :
    r < |x - ((n:ℝ)+1/2)| := by
  rcases le_or_gt n m with h|h
  · have he : (n:ℝ) ≤ m := by exact_mod_cast h
    exact lt_of_lt_of_le (by linarith [hx.1]) (le_abs_self _)
  · have he : (m:ℝ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ n from h)
    exact lt_of_lt_of_le (by linarith [hx.2]) (neg_le_abs _)

namespace Layout
variable (A : Layout t s u w ρ M)
include A

theorem tip_mem : (M:ℝ) ∈ Ioo (8*w) ((M:ℝ)+8*w) := by
  have hM : (4:ℝ) ≤ M := by exact_mod_cast A.size
  constructor <;> linarith [A.narrow,A.thick]

theorem box_tip : tip d M ∈ frameBox d M w := fun _ => A.tip_mem

theorem port_mem (j : Lane d M ι) :
    port t s u ρ j ∈ frameBox d M w ∧ port t s u ρ j j.1 = M := by
  obtain ⟨hb,he⟩ := A.leg j _ (right_mem_segment _ _ _)
  refine ⟨?_,he⟩
  intro a
  by_cases ha : a = j.1
  · rw [ha,he]
    exact A.tip_mem
  · obtain ⟨h₁,h₂⟩ := A.tangent_bounds _ hb a ha
    constructor <;> linarith [A.thick,A.narrow]

theorem free_at (hx : x ∈ frameBox d M w) (hi : x i = M)
    (ha : ∀ j : Lane d M ι, j.1 = i → x ∉ casing j.1 (anchor t u j) w ρ) :
    x ∈ free t u w ρ M := by
  refine ⟨⟨hx,i,?_⟩,?_⟩
  · rw [hi,sub_self,abs_zero]
    exact div_pos A.thick (by norm_num)
  intro hc
  obtain ⟨j,hj⟩ := mem_iUnion.mp hc
  by_cases he : j.1 = i
  · exact ha j he hj
  have hj' : x ∈ casing j.1 (anchor t u j) w (2*ρ) :=
    ⟨hj.1,fun a h => (hj.2 a h).trans (by linarith [A.radius])⟩
  have h := (A.tangent_bounds _ hj' i (Ne.symm he)).2
  linarith

theorem far_corner {a : Fin d} (ha : a ≠ i) (hx : x ∈ frameBox d M w)
    (hi : x i = M) (he : x a = M) : x ∈ free t u w ρ M := by
  apply A.free_at hx hi
  intro j hj hx'
  have ht : x ∈ casing j.1 (anchor t u j) w (2*ρ) :=
    ⟨hx'.1,fun a h => (hx'.2 a h).trans (by linarith [A.radius])⟩
  have h := (A.tangent_bounds _ ht a (by rwa [hj])).2
  linarith

theorem clear (hx : x ∈ frameBox d M w) (hi : x i = M) {n : ℕ}
    (hr : x (s i) ∈ Icc ((n:ℝ)+1/2+2*ρ) ((n:ℝ)+1)) : x ∈ free t u w ρ M := by
  apply A.free_at hx hi
  intro j hj hx'
  have he := hx'.2 (s j.1) (A.side j.1)
  rw [A.anchor_row j] at he
  exact (row_clear A.radius A.small (n := index j (s j.1) (A.side j.1))
    (show x (s j.1) ∈ Icc ((n:ℝ)+1/2+2*ρ) ((n:ℝ)+1) by rwa [hj])).not_ge he

theorem access (j : Lane d M ι) :
    ∃ a b : X d, segment ℝ (port t s u ρ j) a ⊆ free t u w ρ M ∧
      segment ℝ a b ⊆ free t u w ρ M ∧ segment ℝ b (tip d M) ⊆ free t u w ρ M := by
  let i := j.1
  let n := index j (s i) (A.side i)
  let r : ℝ := (n:ℝ)+1
  let p := port t s u ρ j
  let a := Function.update p (s i) r
  let b := Function.update (tip d M) (s i) r
  have hr : r ≤ (M:ℝ) := by
    change (n:ℝ)+1 ≤ M
    exact_mod_cast (show n+1 ≤ M from index_lt j (s i) (A.side i))
  have hr' : 1 ≤ r := by unfold r; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrv : r ∈ Ioo (8*w) ((M:ℝ)+8*w) := by
    constructor <;> linarith [A.thick,A.narrow]
  obtain ⟨hp,hi⟩ := A.port_mem j
  have ha : a ∈ frameBox d M w := by
    intro k
    by_cases hk : k = s i
    · simpa only [a,hk,Function.update_self] using hrv
    · rw [show a k = p k from Function.update_of_ne hk _ _]
      exact hp _
  have hb : b ∈ frameBox d M w := by
    intro k
    by_cases hk : k = s i
    · simpa only [b,hk,Function.update_self] using hrv
    · rw [show b k = tip d M k from Function.update_of_ne hk _ _]
      exact A.box_tip _
  have hai : a i = (M:ℝ) := (Function.update_of_ne (A.side i).symm _ _).trans hi
  have hbi : b i = (M:ℝ) := Function.update_of_ne (A.side i).symm _ _
  have hbt : b (t i) = (M:ℝ) := Function.update_of_ne (A.axes i).symm _ _
  have hps : port t s u ρ j (s i) = (n:ℝ)+1/2+2*ρ := by
    change port t s u ρ j (s j.1) = _
    rw [port,Pi.add_apply,A.anchor_row j,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one]
  have has : a (s i) = (n:ℝ)+1 := Function.update_self _ _ _
  have hbs : b (s i) = (n:ℝ)+1 := Function.update_self _ _ _
  refine ⟨a,b,?_,?_,?_⟩
  · intro x hx
    apply A.clear (box_convex.segment_subset hp ha hx) (segment_coord hx hi hai) (n := n)
    have he := segment_upper hx (i := s i) (by rw [hps,has]; linarith [A.small])
    rwa [hps,has] at he
  · intro x hx
    apply A.clear (box_convex.segment_subset ha hb hx) (segment_coord hx hai hbi) (n := n)
    rw [segment_coord hx has hbs]
    exact right_mem_Icc.mpr (by linarith [A.small])
  · intro x hx
    exact A.far_corner (A.tangent i) (box_convex.segment_subset hb A.box_tip hx)
      (segment_coord hx hbi rfl) (segment_coord hx hbt rfl)

end Layout
end Milton.P9.Collar
