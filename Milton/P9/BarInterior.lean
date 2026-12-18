import Milton.P9.Bars

/-! The straight replacement is supported strictly inside the reference box. -/
noncomputable section
namespace Milton.P9
open Milton.Elastic Set
variable {d : ℕ} {x : X d}

theorem barBox_iff : x ∈ barBox d ↔ ∀ i, |x i| ≤ 1 := by
  exact ⟨fun h i => abs_le.mpr ⟨h.1 i,h.2 i⟩,
    fun h => ⟨fun i => (abs_le.mp (h i)).1,fun i => (abs_le.mp (h i)).2⟩⟩

theorem interior_barBox_iff : x ∈ interior (barBox d) ↔ ∀ i, |x i| < 1 := by
  have he : barBox d = Set.pi univ (fun _ => Icc (-1:ℝ) 1) := by
    ext z
    simp only [barBox_iff,Set.mem_pi,Set.mem_univ,forall_true_left,mem_Icc,abs_le]
  rw [he,interior_pi_set Set.finite_univ]
  simp [abs_lt]

end Milton.P9
