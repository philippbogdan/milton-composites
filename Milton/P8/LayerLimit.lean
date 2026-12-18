import Milton.P8.LayerTrial

/-!
Pass to a single sequence of layers. Both packing shares and template
fractions converge. Simultaneous estimates at finitely many loads
force convergence in tensor norm.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set Filter Topology

variable {d : ℕ} {p : Phase} {n : X d} {t f g : ℝ}
variable {c₁ c₂ : Cell d} {A B U D : Tensor d}

private theorem tendsto_abs_control {r a : ℕ → ℝ} {x : ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (ha : ∀ i, |a i - x| ≤ r i) :
    Tendsto a atTop (𝓝 x) := by
  have hl : Tendsto (fun i => x - r i) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).sub hr
  have hu : Tendsto (fun i => x + r i) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x := x)).add hr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    (fun i => by linarith only [(abs_le.mp (ha i)).1])
    (fun i => by linarith only [(abs_le.mp (ha i)).2])

theorem tendsto_slabCost {a b r : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 t))
    (hb : Tendsto b atTop (𝓝 (1-t))) (hr : Tendsto r atTop (𝓝 0))
    (x y u v : ℝ) :
    Tendsto (fun i => slabCost t (a i) (b i) x y (u + r i) (v + r i))
      atTop (𝓝 (t*u + (1-t)*v)) := by
  have he := (tendsto_const_nhds (x := t*x+(1-t)*y)).sub
    ((ha.mul_const x).add (hb.mul_const y))
  have hq := (ha.mul (hr.const_add u)).add (hb.mul (hr.const_add v))
  simpa only [slabCost, sub_self, add_zero, zero_add] using he.add hq

theorem layer_regular (hloc : LocalTestsAt d) (hd : 2 ≤ d) (hD : pd D)
    (hr₁ : c₁.avg (frontier c₁.solid) = 0) (hA : response c₁ p D A)
    (hr₂ : c₂.avg (frontier c₂.solid) = 0) (hB : response c₂ p D B)
    (hn : unitNormal n) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hU : selfAdj U)
    (hs : ∀ F, ∃ j, layerStationary (jump p n) A B U t F j) :
    U ∈ joint p D (t*c₁.frac + (1-t)*c₂.frac) := by
  let r := fun k : ℕ => 1 / ((k : ℝ) + 1)
  have hr (k : ℕ) : 0 < r k := by unfold r; positivity
  have hr0 : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let e := stdOrthonormalBasis ℝ (V d)
  let F := probe e
  choose j hj using fun i => hs (F i)
  choose c C a b u v h using fun k =>
    layer_trial hloc hd hD hr₁ hA hr₂ hB hn ht ht1 F j hj (hr k)
  have ha : Tendsto a atTop (𝓝 t) := tendsto_abs_control hr0 (fun k => (h k).covl)
  have hb : Tendsto b atTop (𝓝 (1-t)) := tendsto_abs_control hr0 (fun k => (h k).covr)
  have hu : Tendsto u atTop (𝓝 c₁.frac) := tendsto_abs_control hr0 (fun k => (h k).fracL)
  have hv : Tendsto v atTop (𝓝 c₂.frac) := tendsto_abs_control hr0 (fun k => (h k).fracR)
  have hf : Tendsto (fun k => (c k).frac) atTop (𝓝 (t*c₁.frac + (1-t)*c₂.frac)) := by
    have hh := ((ha.mul (hu.const_sub 1)).add (hb.mul (hv.const_sub 1))).const_sub 1
    rw [show 1 - (t*(1-c₁.frac) + (1-t)*(1-c₂.frac)) =
      t*c₁.frac + (1-t)*c₂.frac by ring] at hh
    exact hh.congr' (Eventually.of_forall fun k => (h k).fraction.symm)
  have hC : Tendsto C atTop (𝓝 U) := by
    apply tendsto_of_probe e hU (fun k => (h k).actual.1)
    intro i
    let X := F i + (1-t) • j i
    let Y := F i - t • j i
    have hq : t * quad A X + (1-t) * quad B Y = quad U (F i) := (hj i).value
    have hp := tendsto_slabCost ha hb hr0 (quad D X) (quad D Y) (quad A X) (quad B Y)
    have hd' := (tendsto_const_nhds (x := 2 * quad U (F i))).sub
      (tendsto_slabCost ha hb hr0 (quad D.inverse (A X)) (quad D.inverse (B Y))
        (quad A X) (quad B Y))
    rw [hq] at hp hd'
    rw [show 2 * quad U (F i) - quad U (F i) = quad U (F i) by ring] at hd'
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hd' hp
      (fun k => (h k).dual i) (fun k => (h k).primal i)
  exact mem_closure_of_tendsto (hf.prodMk_nhds hC)
    (Eventually.of_forall fun k => ⟨c k,(h k).regular,rfl,(h k).actual⟩)

end Milton.P8
