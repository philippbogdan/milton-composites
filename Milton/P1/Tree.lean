import Milton.P1.Envelope
import Milton.P1.Wells
import Milton.Common.TreeTrial
import Milton.Targets.P1

/-!
Passing from the signed tree comparison to the rank-one convex envelope.
A label on each leaf chooses a single phase for both blocks. The mean
of the determinant pairing is exact at every fork.
-/
noncomputable section
namespace Milton.P1
open Milton.Transport Milton.Planar

/-- The second pair of columns of the target mean. -/
def rotated : X 2 2 := ![![0, (1 - t*f₀)/2], ![(1 - t*f₀)/2, 0]]

theorem mean_primal : fst mean = u := by
  funext j
  fin_cases j <;> rfl

theorem mean_dual : snd mean = rotated := by
  funext j
  fin_cases j <;> rfl

/-- Labelled costs include the additive offset. -/
def assigned (M : ℝ) (i : Bool) (F : X 2 4) : ℝ :=
  law M i F + k * (if i then 1 else 0)

theorem assigned_lower {M : ℝ} (hM : 1 ≤ M) (i : Bool) (F : X 2 4) :
    min 0 k ≤ assigned M i F := by
  have hl := law_nonneg hM i F
  cases i
  · simpa [assigned] using (min_le_left (0 : ℝ) k).trans hl
  · simpa [assigned] using (min_le_right (0 : ℝ) k).trans (le_add_of_nonneg_left hl)

theorem assigned_min (M : ℝ) (F : X 2 4) :
    wells (law M) k F = min (assigned M false F) (assigned M true F) := by
  simp [wells, assigned]

theorem assigned_bdd {M : ℝ} (hM : 1 ≤ M) (F : X 2 4) :
    BddBelow (costs (assigned M) F) := by
  refine ⟨min 0 k, ?_⟩
  rintro r ⟨T, g, hT, -, rfl⟩
  simpa only [Tree.avg_const] using
    (Tree.avg_mono hT (a := fun _ => min 0 k)
      (b := fun x => assigned M (T.label x) (g x)) (fun _ => assigned_lower hM _ _))

theorem layerInf_convex {M : ℝ} (hM : 1 ≤ M) :
    RankOneConvex (layerInf (assigned M)) := by
  rintro F H ⟨n, a, h⟩ θ hθ hθ'
  let Z := θ • F + (1 - θ) • H
  have h₀ : Z + (1 - θ) • rankOne n a = F := by
    rw [← h]
    funext j i
    simp only [Z, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have h₁ : Z - θ • rankOne n a = H := by
    rw [← h]
    funext j i
    simp only [Z, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  simpa only [h₀, h₁] using layerInf_rank_one (assigned_bdd hM) Z n a hθ hθ'

theorem layerInf_minorant {M : ℝ} (hM : 1 ≤ M) (F : X 2 4) :
    layerInf (assigned M) F ≤ wells (law M) k F := by
  rw [assigned_min]
  exact le_min (csInf_le (assigned_bdd hM F) (cost_leaf _ _ _))
    (csInf_le (assigned_bdd hM F) (cost_leaf _ _ _))

theorem layerInf_le_RW {M : ℝ} (hM : 1 ≤ M) (F : X 2 4) :
    layerInf (assigned M) F ≤ RW (wells (law M) k) F := by
  refine le_csSup ?_ ⟨_, layerInf_convex hM, layerInf_minorant hM, rfl⟩
  refine ⟨wells (law M) k F, ?_⟩
  rintro _ ⟨V, -, hV, rfl⟩
  exact hV F

theorem tree_select {m n : ℕ} {T : Tree 2} {F : X 2 m} {g : T.Leaf → X 2 m}
    (I : Fin n → Fin m) (h : T.Compatible F g) :
    T.Compatible (fun j => F (I j)) (fun x j => g x (I j)) := by
  induction T generalizing F with
  | leaf i =>
    rw [Tree.Compatible] at h ⊢
    rw [h]
  | node N θ l r hl hr =>
    rw [Tree.Compatible] at h ⊢
    obtain ⟨a,ha,hb⟩ := h
    exact ⟨fun j => a (I j), hl ha, hr hb⟩

theorem tree_pairing {T : Tree 2} {E Y : X 2 2} {e y : T.Leaf → X 2 2}
    (he : T.Compatible E e) (hy : T.Compatible Y y) :
    T.avg (fun x => omega (e x) (y x)) = omega E Y := by
  induction T generalizing E Y with
  | leaf i =>
    rw [Tree.Compatible] at he hy
    rw [Tree.avg, he, hy]
  | node n θ l r hl hr =>
    rw [Tree.Compatible] at he hy
    obtain ⟨a,hel,her⟩ := he
    obtain ⟨b,hyl,hyr⟩ := hy
    rw [Tree.avg, hl hel hyl, hr her hyr]
    simp only [omega, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, rankOne, smul_eq_mul]
    ring

theorem tree_duality {M : ℝ} (hM : 1 ≤ M) {T : Tree 2} (hT : T.Valid)
    {Y : X 2 2} {y : T.Leaf → X 2 2} (hy : T.Compatible Y y) (V : X 2 2) :
    2 * omega V Y - treePower T (phase M) V ≤
      T.avg (fun x => dual M (T.label x) (y x)) := by
  rw [sub_le_comm]
  apply le_treePower
  intro e he
  rw [sub_le_iff_le_add, ← tree_pairing he hy, ← Tree.avg_smul, ← Tree.avg_add]
  exact Tree.avg_mono hT (fun x => complementary hM (T.label x) (e x) (y x))

theorem tree_assigned {M : ℝ} (hM : 1 ≤ M) {T : Tree 2} (hT : T.Valid)
    {g : T.Leaf → X 2 4} (hg : T.Compatible mean g) :
    2 * omega v rotated +
      (treePower T (phase M) u - treePower T (phase M) v + k * T.frac) ≤
      T.avg (fun x => assigned M (T.label x) (g x)) := by
  have h₁ : T.Compatible (fst mean) (fun x => fst (g x)) := tree_select ![0,1] hg
  have h₂ : T.Compatible (snd mean) (fun x => snd (g x)) := tree_select ![2,3] hg
  rw [mean_primal] at h₁
  rw [mean_dual] at h₂
  have ha := treePower_le hT (phase_nonneg hM) h₁
  have hb := tree_duality hM hT h₂ v
  change _ ≤ T.avg (fun x => (phase M (T.label x) (fst (g x)) +
    dual M (T.label x) (snd (g x))) + k * T.chi x)
  rw [Tree.avg_add, Tree.avg_add, Tree.avg_smul, Tree.avg_chi]
  linarith only [ha,hb]

/-- A lower estimate valid at every fraction transfers to the greatest
rank-one convex minorant. No minimizer at an internal node is required. -/
theorem transfer_lower {M η : ℝ} (hM : 1 ≤ M)
    (h : ∀ T : Tree 2, T.Valid → η ≤
      treePower T (phase M) u - treePower T (phase M) v + k * T.frac) :
    2 * omega v rotated + η ≤ RW (wells (law M) k) mean := by
  refine le_trans ?_ (layerInf_le_RW hM mean)
  refine le_csInf (costs_nonempty _ _) ?_
  rintro _ ⟨T,g,hT,hg,rfl⟩
  exact (add_le_add le_rfl (h T hT)).trans (tree_assigned hM hT hg)

end Milton.P1
