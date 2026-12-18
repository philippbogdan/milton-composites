import Milton.P8.FieldLimit

/-! A compact correction for a rough fluctuation is a series of smooth
corrections. The same series is used for every new placement. -/
noncomputable section
namespace Milton.P8.Transport
open Milton.Elastic MeasureTheory Filter Topology Set
variable {d : ℕ} {c : Cell d} {p : Phase} {K : Set (X d)} {q : Patch c.lattice}

/-- A smooth correction in normalized coordinates. Admissibility includes
the zero-mean condition, on the whole period, for every placement. -/
structure Piece (c : Cell d) (p : Phase) (g : Field d) : Prop where
  cont : Continuous g
  support : tsupport g ⊆ openCube d
  admissible : ∀ q : Patch c.lattice, primal c p 0 (q.liftField g)

variable {g : Field d}

def Piece.atPatch (h : Piece c p g) (r : Patch c.lattice) : Full c :=
  asLp (h.admissible r)

theorem Piece.ae_atPatch (h : Piece c p g) (r : Patch c.lattice) :
    ⇑(h.atPatch r) =ᵐ[c.avg] r.liftField g := asLp_ae (h.admissible r)

def Cuts (c : Cell d) (p : Phase) (q : Patch c.lattice) (K : Set (X d)) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ (z : Field d) (hz : primal c p 0 z),
    ∃ (v : Field d) (hv : primal c p 0 v) (g : Field d) (hg : Piece c p g),
      (∀ x ∈ K, g x = v (q.place x)) ∧
      dist (asLp hv) (asLp hz) ≤ (1/2:ℝ) * ‖asLp hz‖ ∧
      ∀ r : Patch c.lattice, ‖hg.atPatch r‖ ≤ M * ‖asLp hz‖

/-- Contraction and telescoping on the region that will be moved. -/
theorem Cuts.series (hh : Cuts c p q K) {z : Field d} (hz : primal c p 0 z) :
    ∃ (u : ℕ → Field d) (hu : ∀ n, primal c p 0 (u n))
      (v : ℕ → Field d) (hv : ∀ n, Piece c p (v n)) (C : ℝ),
      u 0 = z ∧ Tendsto (fun n => asLp (hu n)) atTop (𝓝 0) ∧
      (∀ n x, x ∈ K → v n x = u n (q.place x) - u (n+1) (q.place x)) ∧
      ∀ n r, ‖(hv n).atPatch r‖ ≤ C * ((1/2:ℝ)^n) := by
  obtain ⟨M,hM,hh⟩ := hh
  let S := {a : Field d // primal c p 0 a}
  choose w hw v hv ha hb hc using fun a : S => hh a.val a.property
  let step (a : S) : S := ⟨a.val - w a,by
    simpa only [sub_zero] using primal_sub a.property (hw a)⟩
  let a (n : ℕ) : S := (step^[n]) ⟨z,hz⟩
  have next (n : ℕ) : a (n+1) = step (a n) := Function.iterate_succ_apply' _ _ _
  have bound (n : ℕ) :
      ‖asLp (a n).property‖ ≤ (1/2:ℝ)^n * ‖asLp hz‖ := by
    induction n with
    | zero => simp [a]
    | succ n ih =>
      have he : asLp (a (n+1)).property = asLp (a n).property - asLp (hw (a n)) := by
        rw [next]
        apply Lp.ext
        filter_upwards [asLp_ae (step (a n)).property, Lp.coeFn_sub (asLp (a n).property)
          (asLp (hw (a n))), asLp_ae (a n).property, asLp_ae (hw (a n))] with x hx hs hx' hw'
        rw [hx,hs,Pi.sub_apply,hx',hw']
        rfl
      rw [he,← dist_eq_norm (asLp (a n).property) (asLp (hw (a n))),
        dist_comm (asLp (a n).property) (asLp (hw (a n))),pow_succ]
      exact (hb (a n)).trans (by linarith only [ih])
  refine ⟨fun n => (a n).val,fun n => (a n).property,fun n => v (a n),fun n => hv (a n),
    M * ‖asLp hz‖,rfl,?_,?_,?_⟩
  · apply tendsto_iff_dist_tendsto_zero.mpr
    have hd (n : ℕ) : dist (asLp (a n).property) 0 ≤ (1/2:ℝ)^n * ‖asLp hz‖ := by
      rw [dist_zero_right (asLp (a n).property)]
      exact bound n
    refine squeeze_zero (fun n => dist_nonneg (x := asLp (a n).property) (y := 0)) hd ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const ‖asLp hz‖
  · intro n x hx
    change v (a n) x = (a n).val (q.place x) - (a (n+1)).val (q.place x)
    rw [ha _ x hx,next]
    exact (sub_sub_cancel _ _).symm
  · intro n r
    exact (hc (a n) r).trans (by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left (bound n) hM.le |>.trans_eq (mul_assoc _ _ _).symm)

theorem sum_cancel {E : Type*} [AddCommGroup E] (a : ℕ → E) (n : ℕ) :
    ∑ k ∈ Finset.range n, (a k - a (k+1)) = a 0 - a n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; abel

end Milton.P8.Transport

