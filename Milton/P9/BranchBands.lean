import Milton.P9.BranchPressure

/-!
# Separate intervals for the transverse components

Only one transverse pressure is subdivided in any of these bands.
The number of boundary faces grows linearly in the rod count. A second
cutoff, disjoint from all bands, routes the load to the child boxes.
-/
noncomputable section
namespace Milton.P9.Branch.Cell
open Milton.Elastic Milton.P9.Joint MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ} {i k j : Fin d}

def tick (k : Fin d) (s : ℝ) : ℝ := -3/4 + (4*(k.val:ℝ)+s)/(16*(d:ℝ))
def lo (k : Fin d) := tick k 0
def start (k : Fin d) := tick k 1
def stop (k : Fin d) := tick k 3
def hi (k : Fin d) := tick k 4

theorem ticks (k : Fin d) :
    -3/4 ≤ lo k ∧ lo k < start k ∧ start k < stop k ∧ stop k < hi k ∧ hi k ≤ -1/2 := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast (Nat.zero_le k.val).trans_lt k.isLt
  have h : (k.val:ℝ) + 1 ≤ d := by exact_mod_cast k.isLt
  have hmono : StrictMono (tick k) := by
    intro s t hst
    apply add_lt_add_right
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  refine ⟨?_,hmono (by norm_num : (0:ℝ) < 1),hmono (by norm_num : (1:ℝ) < 3),
    hmono (by norm_num : (3:ℝ) < 4),?_⟩
  · unfold lo tick
    exact le_add_of_nonneg_right (by positivity)
  · unfold hi tick
    have h' : (4*(k.val:ℝ)+4)/(16*d) ≤ 1/4 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith

theorem before (h : j < k) : hi j ≤ lo k := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast (Nat.zero_le k.val).trans_lt k.isLt
  have hj : (j.val:ℝ) + 1 ≤ k.val := by exact_mod_cast (show j.val + 1 ≤ k.val from h)
  unfold hi lo tick
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith) (by positivity))

theorem disjoint_band (hne : j ≠ k) {t : ℝ} (ht : t ∈ Icc (start k) (stop k)) :
    t ∉ Ioo (lo j) (hi j) := by
  intro he
  obtain ⟨_,hl,_,hr,_⟩ := ticks k
  rcases lt_or_gt_of_ne hne with h|h
  · exact (he.2.trans_le (before h)).not_ge (hl.le.trans ht.1)
  · exact (ht.2.trans_lt (hr.trans_le (before h))).not_ge he.1.le

theorem middle_off (k : Fin d) {t : ℝ} (ht : |t| ≤ radius d) :
    t ∉ Ioo (lo k) (hi k) := by
  intro he
  linarith [(abs_le.mp ht).1,(size d).2,(ticks k).2.2.2.2,he.2]

theorem child_off (k : Fin d) {t : ℝ} (ht : t ∈ Icc (start k) (stop k)) :
    t ∉ Ioo (-1/2:ℝ) (1/2) := by
  intro he
  linarith [ht.2,(ticks k).2.2.2.1,(ticks k).2.2.2.2,he.1]

theorem slides (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ ψ : Fin d → ℝ → ℝ, ∀ k : Fin d, Slide (start k) (stop k) C (ψ k) := by
  choose c hc ψ hψ using fun k : Fin d => slide_exists (ticks k).2.2.1
  let C := 1 + ∑ k, c k
  have hnonneg : 0 ≤ ∑ k, c k := Finset.sum_nonneg fun k _ => (hc k).le
  refine ⟨C,by unfold C; positivity,ψ,fun k => ?_⟩
  have hk := Finset.single_le_sum (s := Finset.univ) (f := c) (fun j _ => (hc j).le)
    (Finset.mem_univ k)
  exact ⟨(hψ k).smooth,(hψ k).left,(hψ k).right,fun x hx =>
    ((hψ k).bound _ hx).trans (hk.trans (le_add_of_nonneg_left zero_le_one))⟩

end Milton.P9.Branch.Cell
