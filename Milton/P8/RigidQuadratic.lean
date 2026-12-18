import Milton.P8.RigidCoordinates

/-!
Choosing a common lattice. Perturb a rank-one map by a small multiple of
the identity. Its inverse supplies the period. Only transformed readings
are taken to the limit, so there is no limiting inverse to justify.
-/
noncomputable section
namespace Milton.P8.Rigid.Algebra
open Milton.Elastic Filter Topology

variable {d : ℕ} {e : V d}

theorem quadratic_ne (he : e ≠ 0) : ∃ z, dotProduct z (stretch e z) ≠ 0 := by
  by_contra! h
  have hv (x y : X d) : dotProduct x (stretch e y) = 0 := by
    have hh := h (x+y)
    have hadd : stretch e (x+y) = stretch e x + stretch e y := (stretchMap e).map_add x y
    rw [hadd, add_dotProduct, dotProduct_add, dotProduct_add, h x, h y,
      stretch_symm e y x] at hh
    linarith only [hh]
  apply he
  apply Subtype.ext
  ext ⟨i,j⟩
  have h' := hv (ev i) (ev j)
  rw [ev_dot, stretch_ev] at h'
  exact h'

theorem near_nonzero {u : ℝ → ℝ} (hu : Continuous u) (h : u 0 ≠ 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), u t ≠ 0 := by
  have ht : Tendsto u (𝓝[>] (0:ℝ)) (𝓝 (u 0)) :=
    (hu.tendsto 0).mono_left nhdsWithin_le_nhds
  rcases lt_or_gt_of_ne h with h | h
  · exact (ht.eventually_lt_const h).mono fun _ hx => hx.ne
  · exact (ht.eventually_const_lt h).mono fun _ hx => hx.ne'

theorem near_avoid (a : ℝ) : ∀ᶠ t in 𝓝[>] (0:ℝ), t ≠ a := by
  by_cases h : a = 0
  · subst a
    exact (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).mono
      (fun _ ht => ht.ne')
  · have he := near_nonzero (u := fun t => t-a) (continuous_id.sub continuous_const)
      (by simpa using h)
    exact he.mono fun _ ht => sub_ne_zero.mp ht

def perturbed (z p : X d) (t : ℝ) : X d →ₗ[ℝ] X d where
  toFun x := dotProduct z x • p + t • x
  map_add' := by
    intro x y
    rw [dotProduct_add,add_smul,smul_add,add_add_add_comm]
  map_smul' := by
    intro a x
    rw [RingHom.id_apply,dotProduct_smul,smul_eq_mul,smul_add,smul_smul a (dotProduct z x) p,smul_comm t a x]

theorem perturbed_injective (z p : X d) {t : ℝ} (ht : t ≠ 0)
    (hn : t ≠ -dotProduct z p) : Function.Injective (perturbed z p t) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  change dotProduct z x • p + t • x = 0 at hx
  have hp : dotProduct z x * (t + dotProduct z p) = 0 := by
    have hh := congrArg (dotProduct z) hx
    simp only [dotProduct_add,dotProduct_smul,smul_eq_mul,dotProduct_zero] at hh
    linarith only [hh]
  have hn' : t + dotProduct z p ≠ 0 := fun h => hn (eq_neg_of_add_eq_zero_left h)
  rw [(mul_eq_zero.mp hp).resolve_right hn', zero_smul,zero_add] at hx
  exact (smul_eq_zero.mp hx).resolve_left ht

def movingRow (z p : X d) (i : Fin d) (t : ℝ) : X d :=
  p i • z + t • ev i

theorem lattice_near (z p : X d) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ L : Lattice d, ∀ i, row L i = movingRow z p i t := by
  filter_upwards [near_avoid 0, near_avoid (-dotProduct z p)] with t ht hn
  have hi := perturbed_injective z p ht hn
  let E := (LinearEquiv.ofBijective (perturbed z p t)
    ⟨hi,(LinearMap.injective_iff_surjective (f := perturbed z p t)).mp hi⟩).toContinuousLinearEquiv
  refine ⟨E.symm,fun i => ?_⟩
  ext j
  change (dotProduct z (ev j) • p + t • ev j) i = _
  rw [dot_ev]
  simp only [movingRow,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hh : ev j i = ev i j := by
    simp [ev, Pi.single_apply, eq_comm]
  rw [hh,mul_comm (z j)]

def movingColumn (z p : X d) (e : V d) (i j : Fin d) (t : ℝ) :=
  dotProduct (movingRow z p j t) (stretch e (movingRow z p i t))

theorem movingColumn_zero (z p : X d) (e : V d) (i j : Fin d) :
    movingColumn z p e i j 0 =
      p j * (p i * dotProduct z (stretch e z)) := by
  simp only [movingColumn,movingRow,zero_smul,add_zero]
  have hs : stretch e (p i • z) = p i • stretch e z := (stretchMap e).map_smul _ _
  rw [hs,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]

theorem movingColumn_continuous (z p : X d) (e : V d) (i j : Fin d) :
    Continuous (movingColumn z p e i j) := by
  have hc (k : Fin d) : Continuous (movingRow z p k) :=
    continuous_const.add (continuous_id.smul continuous_const)
  unfold movingColumn dotProduct stretch
  exact continuous_finsetSum _ fun k _ =>
    ((continuous_apply k).comp (hc j)).mul (continuous_finsetSum _ fun l _ =>
      continuous_const.mul ((continuous_apply l).comp (hc i)))

theorem column_of_moving {L : Lattice d} {z p : X d} {t : ℝ}
    (hL : ∀ i, row L i = movingRow z p i t) (e : V d) (i j : Fin d) :
    column L e i j = movingColumn z p e i j t := by
  rw [column_apply,hL,hL]
  rfl

theorem lattice_plane {e : V 2} (he : e ≠ 0) :
    ∃ L : Lattice 2, ∀ i j, column L e i j ≠ 0 := by
  obtain ⟨z,hz⟩ := quadratic_ne he
  let p : X 2 := fun _ => 1
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i j, movingColumn z p e i j t ≠ 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      near_nonzero (movingColumn_continuous _ _ _ _ _) ?_
    simpa only [movingColumn_zero,p,one_mul] using hz
  obtain ⟨t,⟨L,hL⟩,h⟩ := ((lattice_near z p).and hh).exists
  exact ⟨L,fun i j => by rw [column_of_moving hL]; exact h i j⟩

def goodThree (L : Lattice 3) (e : V 3) : Prop :=
  column L e 1 0 ≠ column L e 2 0

theorem lattice_space {e : V 3} (he : e ≠ 0) :
    ∃ L : Lattice 3, goodThree L e := by
  obtain ⟨z,hz⟩ := quadratic_ne he
  let p : X 3 := fun i => if i = 2 then 0 else 1
  have hh := near_nonzero ((movingColumn_continuous z p e 1 0).sub
    (movingColumn_continuous z p e 2 0)) (by simp [movingColumn_zero,p,hz])
  obtain ⟨t,⟨L,hL⟩,h⟩ := ((lattice_near z p).and hh).exists
  refine ⟨L,?_⟩
  rw [goodThree,column_of_moving hL,column_of_moving hL]
  exact sub_ne_zero.mp h

end Milton.P8.Rigid.Algebra
