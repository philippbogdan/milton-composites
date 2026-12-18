import Milton.P8.Inserts
import Milton.P8.LocalTestsAt

/-! Local test lists at a fixed dimension. -/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set Filter Topology
open scoped InnerProductSpace

variable {d n m : ℕ} {p : Phase} {c : Cell d}
variable {A B D : Tensor d} {f ε : ℝ}

theorem regular_insert_at (hloc : LocalTestsAt d)
    (hD : pd D) (hA : response c p D A) (hchar : dualCharacterization c p)
    (hreg : c.avg (frontier c.solid) = 0)
    (F : Fin n → V d) (G : Fin m → V d) (hε : 0 < ε) :
    ∃ U, Insert p D c.frac F (fun j => A (G j))
      (fun i => quad A (F i)) (fun j => quad A (G j)) ε U := by
  have hε₂ := half_pos hε
  choose z hz hez using fun i => primal_near hA (F i) hε₂
  choose y hy hey using fun j => dual_exists_of_characterization hD hA hchar (G j)
  obtain ⟨U,hU,hm,hr,hf,hu,hl⟩ :=
    hloc p D hD c hreg n m F z (fun j => A (G j)) y hz hy _ hε₂
  refine ⟨U,hU,hm,hr,hf.trans (half_le_self hε.le), ?_, ?_⟩
  · intro i
    obtain ⟨z',hz',he'⟩ := hu i
    exact ⟨z',hz',by linarith only [he', hez i]⟩
  · intro j
    obtain ⟨y',hy',hs',he'⟩ := hl j
    rw [hey j] at he'
    exact ⟨y',hy',hs',by linarith only [he', hε]⟩

theorem regular_insert_pd_at (hloc : LocalTestsAt d)
    (hD : pd D) (hA : response c p D A) (ha : pd A) (hchar : dualCharacterization c p)
    (hreg : c.avg (frontier c.solid) = 0)
    (F : Fin n → V d) (H : Fin m → V d) (hε : 0 < ε) :
    ∃ U, Insert p D c.frac F H
      (fun i => quad A (F i)) (fun j => quad A.inverse (H j)) ε U := by
  simpa only [apply_inverse ha, inverse_quad_apply ha] using
    regular_insert_at hloc hD hA hchar hreg F (fun j => A.inverse (H j)) hε

theorem joint_insert_at (hloc : LocalTestsAt d)
    (hD : pd D) (ha : pd A) (hA : A ∈ joint p D f)
    (hchar : ∀ c : Cell d, dualCharacterization c p)
    (F : Fin n → V d) (H : Fin m → V d) (hε : 0 < ε) :
    ∃ U, Insert p D f F H
      (fun i => quad A (F i)) (fun j => quad A.inverse (H j)) ε U := by
  have hε₂ := half_pos hε
  obtain ⟨c,B,hreg,hB,hb,hfrac,hF,hH⟩ := joint_near hD ha hA F H hε₂
  obtain ⟨U,hU⟩ := regular_insert_pd_at hloc hD hB hb (hchar c) hreg F H hε₂
  refine ⟨U,hU.inside,hU.measurable,hU.regular, ?_, ?_, ?_⟩
  · have h := abs_sub_le (cubeFrac U) c.frac f
    linarith only [h, hfrac, hU.fraction]
  · intro i
    obtain ⟨z,hz,he⟩ := hU.upper i
    exact ⟨z,hz,by linarith only [he,hF i]⟩
  · intro j
    obtain ⟨y,hy,hs,he⟩ := hU.lower j
    exact ⟨y,hy,hs,by linarith only [he,hH j]⟩

end Milton.P8
