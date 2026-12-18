import Milton.P9.BlockTile
import Milton.P9.BlockForce
import Milton.P9.PatchBars
import Milton.Common.ConnectedChord

/-!
Sum the tile corrections using bounded overlap on each face. The
remaining small high-face term is balanced as a whole, so the open
rim suffices for its correction after the period has been chosen.
-/
noncomputable section
namespace Milton.P9.Central
open Milton.Elastic Set MeasureTheory
open scoped ContDiff

variable {d M : ℕ} {w B B' C C' : ℝ} {S T : V d}
variable {F G : X d → X d} {σ τ : Field d}

structure Solution (M : ℕ) (w C : ℝ) (S : V d) (F : X d → X d) (σ : Field d) : Prop where
  smooth : ContDiff ℝ ∞ σ
  inside : tsupport σ ⊆ bulk d M w
  bound : ∀ x, ‖σ x‖ ≤ C
  solid : ∀ x ∈ core d M w, σ x = S
  div : ∀ x, divStress σ x = F x

theorem Solution.add (h : Solution M w C S F σ) (h' : Solution M w C' T G τ) :
    Solution M w (C+C') (S+T) (F+G) (σ+τ) := by
  refine ⟨h.smooth.add h'.smooth,(tsupport_add _ _).trans (union_subset h.inside h'.inside),
    fun x => (norm_add_le _ _).trans (add_le_add (h.bound x) (h'.bound x)),?_,?_⟩
  · intro x hx
    rw [Pi.add_apply,h.solid x hx,h'.solid x hx]
  · intro x
    change divStress (fun y => σ y + τ y) x = F x + G x
    rw [divStress_add h.smooth h'.smooth,h.div,h'.div]

theorem Solution.mul (h : Solution M w C S F σ) (a : ℝ) :
    Solution M w (|a| * C) (a • S) (a • F) (a • σ) := by
  refine ⟨h.smooth.const_smul a,?_,?_,?_,?_⟩
  · exact (tsupport_comp_subset (g := fun u : V d => a • u) (smul_zero _) σ).trans h.inside
  · intro x
    rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.bound x) (abs_nonneg _)
  · intro x hx
    rw [Pi.smul_apply,h.solid x hx]
  · intro x
    change divStress (fun y => a • σ y) x = a • F x
    rw [divStress_smul h.smooth,h.div]

theorem Solution.mono (h : Solution M w C S F σ) (hle : C ≤ C') :
    Solution M w C' S F σ :=
  ⟨h.smooth,h.inside,fun x => (h.bound x).trans hle,h.solid,h.div⟩

theorem correct_side (S : V d) (hw : 0 < w) (hw' : w < 1/64)
    (hb : 0 < B) (hb' : 0 < B') :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {M : ℕ}, Size M w → ∀ (s : Bool) (P Q : FacePressure d M),
      Ready w B s P → Ready w B' s Q →
      ∃ σ : Field d, Solution M w A 0 (total S P-total S Q) σ := by
  choose a ha hu using fun i => correct_tile hw hw' i hb hb' (column S i)
  refine ⟨∑ i, ((6^d:ℕ):ℝ)*a i,Finset.sum_nonneg fun i _ =>
    mul_nonneg (by positivity) (ha i),?_⟩
  intro M h s P Q hp hq
  choose τ ht using fun i k => hu i h s k _ _ (hp i k) (hq i k)
  let u := fun i x => ∑ k, τ i k x
  have hd (i) : ContDiff ℝ ∞ (u i) := ContDiff.sum fun k _ => (ht i k).smooth
  have hz (x : X d) (hb : x ∉ bulk d M w ∨ x ∈ core d M w) : (∑ i, u i x) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
    apply image_eq_zero_of_notMem_tsupport
    intro hx
    have hh := (ht i k).inside hx
    exact hb.elim (fun he => he (box_bulk h hh)) (box_not_core h hh)
  refine ⟨fun x => ∑ i, u i x,ContDiff.sum fun i _ => hd i,?_,?_,
    fun x hx => hz x (Or.inr hx),?_⟩
  · apply closure_minimal _ (compact_bulk d M w).isClosed
    exact fun x hx => by_contra fun hn => hx (hz x (Or.inl hn))
  · intro x
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      norm_tile_sum h (fun k => (ht i k).inside) (ha i) (fun k => (ht i k).bound) x)
  · intro x
    rw [divStress_sum hd,Pi.sub_apply,total,total,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold u faceLoad
    rw [divStress_sum (σ := τ i) (fun k => (ht i k).smooth),← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [(ht i k).div,changeLoad,sub_smul]

theorem correct_residual (hd : 3 ≤ d) (h : Size M w) (hb : 0 < B)
    (D : V d) (hD : (∑ i, column D i) = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ η : ℝ, 0 < η → η ≤ ε → ∀ P : FacePressure d M,
      Ready w B true P → ∃ σ : Field d, Solution M w 1 0 (η • total D P) σ := by
  obtain ⟨C,hC,hsol⟩ := connected_correction (rim_open d M w) (rim_connected hd h)
    (pad_compact d M w) (pad_rim h)
  let A := ∑ i, ∑ _k : FaceTile M i, B*‖column D i‖
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun _ _ => by positivity
  have hpos : 0 < C*A+1 := by positivity
  refine ⟨1/(C*A+1),by positivity,?_⟩
  intro η hη hη' P hp
  obtain ⟨σ,hs,_,hu,hdiv,hbound⟩ := hsol A hA _ (hp.smooth D) (hp.support D)
    (hp.bound D) (hp.force h D hD) (hp.torque h D hD)
  have he : Solution M w (C*A) 0 (total D P) σ := by
    refine ⟨hs,hu.trans rim_bulk,hbound,?_,fun x => funext (hdiv x)⟩
    intro x hx
    exact image_eq_zero_of_notMem_tsupport (fun hy => rim_not_core h (hu hy) hx)
  have hle : |η| * (C*A) ≤ 1 := by
    rw [abs_of_pos hη]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hη.le).trans
      ((le_div_iff₀ hpos).mp hη')
  exact ⟨_,by simpa only [smul_zero] using (he.mul η).mono hle⟩

end Milton.P9.Central
