import Milton.P8.MoveLimit

/-! Patchwise moving corrections on one periodic cell. They are zero off
their own boxes, allowing the full list of holes to move simultaneously,
even if some supporting boxes share boundary points. -/
noncomputable section
namespace Milton.P8.Transport
open Milton.Elastic MeasureTheory Filter Topology Set
variable {d : ℕ} {c : Cell d} {p : Phase} {H : V d} {z : Field d}
  {α J : Type} [MetricSpace α] [Fintype J] {q : α → J → Patch c.lattice}
  {U : J → Set (X d)} {C : α → Cell d} {a : α} {V' : J → α → Full c}

theorem eval_sum {ι : Type} [Fintype ι] (u : ι → Full c) :
    ∀ᵐ x ∂c.avg, (∑ i, u i) x = ∑ i, u i x := by
  classical
  suffices ∀ s : Finset ι, ∀ᵐ x ∂c.avg, (∑ i ∈ s, u i) x = ∑ i ∈ s, u i x from this _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero _ _ _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [ih,Lp.coeFn_add (u i) (∑ j ∈ s,u j)] with x hx ha
    rw [ha,Pi.add_apply,hx]

def adjusted (u : Full c) (v : J → α → Full c) (a x : α) : Full c :=
  u + ∑ j, (v j x - v j a)

omit [MetricSpace α] in
theorem adjusted_values (hz : primal c p H z) (v : J → α → Full c) (a x : α) :
    ∀ᵐ y ∂c.avg, adjusted (asLp hz) v a x y =
      z y + ∑ j, (v j x y - v j a y) := by
  have he : ∀ᵐ y ∂c.avg, ∀ j, (v j x - v j a) y = v j x y - v j a y :=
    ae_all_iff.mpr fun _ => Lp.coeFn_sub _ _
  filter_upwards [asLp_ae hz,Lp.coeFn_add (asLp hz) (∑ j, (v j x - v j a)),
    eval_sum (fun j => v j x - v j a),he] with y hy ha hs he'
  rw [adjusted,ha,Pi.add_apply,hy,hs]
  simp only [he']

omit [Fintype J] in
private theorem distinct_off {r : J → Patch c.lattice}
    (hd : Pairwise fun i j => Disjoint (r i).region (r j).region)
    {y : X d} {i j : J} (hi : y ∈ (r i).region) (hj : j ≠ i) : y ∉ (r j).region :=
  disjoint_left.mp (hd hj.symm) hi

/-- A dual correction vanishes on every new hole. On hole j only
the j-th pair of compact terms survives, and they cancel the old field. -/
theorem adjusted_zero (hz : primal c p H z)
    (hi : ∀ x j, (q x j).region ⊆ c.solid)
    (hd : ∀ x, Pairwise fun i j => Disjoint (q x i).region (q x j).region)
    (hu : ∀ j, Cubical (U j)) (hc : ∀ x, Filling c (q x) U (C x))
    (hs : ∀ᵐ y ∂c.avg, y ∉ (C a).solid → z y = 0)
    (hv : ∀ j, Moves c p (fun x => q x j) (U j) a (z - fun _ => H) (V' j)) :
    ∀ᶠ x in 𝓝 a, ∀ᵐ y ∂c.avg, y ∉ (C x).solid →
      adjusted (asLp hz) V' a x y = 0 := by
  classical
  have hshift : ∀ᶠ x in 𝓝 a, ∀ j, ∀ᵐ y ∂c.avg, y ∈ (q x j).holes (U j) →
      y ∈ (q x j).region ∧ y ∈ (q a j).region ∧
      V' j x y = z ((q a j).place ((q x j).coord y)) - H ∧ V' j a y = z y - H :=
    eventually_all.mpr fun j => (hv j).values
  have hoff (x) : ∀ᵐ y ∂c.avg, ∀ j, y ∉ (q x j).region → V' j x y = 0 :=
    ae_all_iff.mpr fun j => (hv j).outside x
  have hs' (j) : ∀ᵐ y ∂c.avg, (q a j).coord y ∈ U j → z y = 0 := by
    filter_upwards [hs,ae_mem_openPeriod c.lattice] with y hy hop
    intro hm
    apply hy
    rw [(hc a).solid]
    exact fun h => h.2 (mem_iUnion.mpr ⟨j,((q a j).holes_mem_iff hop
      (hu j).subset_openCube).mpr hm⟩)
  filter_upwards [hshift] with x hx
  have hs'' : ∀ᵐ y ∂c.avg, ∀ j, y ∈ (q x j).region →
      (q a j).coord ((q a j).place ((q x j).coord y)) ∈ U j →
        z ((q a j).place ((q x j).coord y)) = 0 :=
    ae_all_iff.mpr fun j => ae_placement _ _ (hs' j)
  filter_upwards [hs,hoff x,hoff a,hs'',ae_all_iff.mpr hx,adjusted_values hz V' a x,
    ae_mem_openPeriod c.lattice] with y hy hn ho hz' hh he hop
  intro h
  rw [he]
  by_cases hys : y ∈ c.solid
  · have hmem : y ∈ ⋃ j, (q x j).holes (U j) := by
      by_contra hn
      apply h
      rw [(hc x).solid]
      exact ⟨hys,hn⟩
    obtain ⟨i,hi'⟩ := mem_iUnion.mp hmem
    obtain ⟨hni,hoi,he₁,he₂⟩ := hh i hi'
    have hzi := hz' i hni
    rw [Patch.coord_place] at hzi
    have h₀ := hzi (((q x i).holes_mem_iff hop (hu i).subset_openCube).mp hi')
    rw [Finset.sum_eq_single i]
    · rw [he₁,he₂,h₀]
      abel
    · intro j _ hj
      rw [hn j (distinct_off (hd x) hni hj),ho j (distinct_off (hd a) hoi hj),sub_zero]
    · simp
  · have hzy := hy (by rw [(hc a).solid]; exact fun h => hys h.1)
    rw [hzy,zero_add]
    apply Finset.sum_eq_zero
    intro j _
    rw [hn j (fun hy => hys (hi x j hy)),ho j (fun hy => hys (hi a j hy)),sub_zero]

theorem transport (hz : primal c p H z)
    (hb : ∀ j, Continuous (fun x => (q x j).base))
    (hs : ∀ j, Continuous (fun x => (q x j).side))
    (hi : ∀ x j, (q x j).region ⊆ c.solid)
    (hd : ∀ x, Pairwise fun i j => Disjoint (q x i).region (q x j).region)
    (hu : ∀ j, Cubical (U j)) (hc : ∀ x, Filling c (q x) U (C x))
    (h0 : ∀ᵐ y ∂c.avg, y ∉ (C a).solid → z y = 0) :
    ∃ v : α → Full c, Continuous v ∧ (∀ x, Rep c p H (v x)) ∧ v a = asLp hz ∧
      ∀ᶠ x in 𝓝 a, ∀ᵐ y ∂c.avg, y ∉ (C x).solid → v x y = 0 := by
  have hz' : primal c p 0 (z - fun _ => H) := by
    simpa only [sub_self] using primal_sub hz (primal_const c p H)
  choose V' hv using fun j => move a (hb j) (hs j) (hu j) hz'
  refine ⟨adjusted (asLp hz) V' a,?_,?_,?_,adjusted_zero hz hi hd hu hc h0 hv⟩
  · exact continuous_const.add (continuous_finsetSum _ fun j _ =>
      (hv j).cont.sub continuous_const)
  · intro x
    have hr : Rep c p H (asLp hz) := ⟨z,hz,asLp_ae hz⟩
    have hd' (j) : Rep c p 0 (V' j x - V' j a) := by
      simpa only [sub_zero] using rep_sub ((hv j).compatible x) ((hv j).compatible a)
    simpa only [adjusted,add_zero] using rep_add hr (rep_sum Finset.univ _ hd')
  · simp [adjusted]

end Milton.P8.Transport
