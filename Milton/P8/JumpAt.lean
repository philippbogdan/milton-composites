import Milton.P8.Jump

/-! Separating any nonzero mode in every dimension at least two. -/
noncomputable section
namespace Milton.P8
open Milton.Elastic

variable {d : ℕ}

theorem exists_not_mem_jump_at (hd : 2 ≤ d) (p : Phase) {e : V d} (he : e ≠ 0) :
    ∃ n, unitNormal n ∧ e ∉ jump p n := by
  by_contra! hall
  have h (n : X d) (hn : n ≠ 0) : e ∈ jump p n := by
    obtain ⟨m,hm,he⟩ := normalize_jump p hn
    rw [he]
    exact hall m hm
  have haxis (i : Fin d) : e ∈ jump p (Pi.single i 1) :=
    h _ (by intro h; have h' := congrFun h i; simp at h')
  apply he
  apply Subtype.ext
  ext ⟨i,j⟩
  change e.val (i,j) = 0
  cases p with
  | rigid =>
    simpa [Pi.single_apply] using (mem_orthogonal_strainJump _ e).mp (haxis j) i
  | void =>
    have hz (k : Fin d) : e.val (k,k) = 0 := by
      let l : Fin d := if k.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
      have hkl : k ≠ l := by
        intro hh
        have hv := congrArg Fin.val hh
        unfold l at hv
        split at hv <;> simp at hv <;> omega
      obtain ⟨a,ha⟩ := haxis l
      rw [ha]
      simp [hkl]
    obtain ⟨a,ha⟩ := h (fun _ => 1) (by intro h; have h' := congrFun h i; simp at h')
    have hm (k : Fin d) : a k = 0 := by
      have h' := ha k k
      rw [hz] at h'
      linarith
    rw [ha,hm,hm]
    ring

end Milton.P8
