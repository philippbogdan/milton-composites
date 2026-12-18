import Milton.P8.LayerProbe
import Milton.P8.InsertsAt

/-!
Approximate a two-child layer of actual regular cells. Either child may
have a singular response. The dual probes on each side are chosen in
the range of that child's response by stationarity.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set

variable {d m : ℕ} {p : Phase} {n : X d} {t ε : ℝ}
variable {c₁ c₂ : Cell d} {A B U D : Tensor d}

structure LayerTrial (p : Phase) (D A B U : Tensor d) (t f g ε : ℝ)
    (F j : Fin m → V d) (c : Cell d) (C : Tensor d) (a b u v : ℝ) : Prop where
  regular : c.avg (frontier c.solid) = 0
  actual : response c p D C
  covl : |a-t| ≤ ε
  covr : |b-(1-t)| ≤ ε
  fracL : |u-f| ≤ ε
  fracR : |v-g| ≤ ε
  fraction : c.frac = 1 - (a * (1-u) + b * (1-v))
  primal : ∀ i,
    let X := F i + (1-t) • j i
    let Y := F i - t • j i
    quad C (F i) ≤ slabCost t a b (quad D X) (quad D Y) (quad A X + ε) (quad B Y + ε)
  dual : ∀ i,
    let X := F i + (1-t) • j i
    let Y := F i - t • j i
    2 * quad U (F i) - slabCost t a b (quad D.inverse (A X)) (quad D.inverse (B Y))
      (quad A X + ε) (quad B Y + ε) ≤ quad C (F i)

theorem layer_trial (hloc : LocalTestsAt d) (hd : 2 ≤ d) (hD : pd D)
    (hr₁ : c₁.avg (frontier c₁.solid) = 0) (hA : response c₁ p D A)
    (hr₂ : c₂.avg (frontier c₂.solid) = 0) (hB : response c₂ p D B)
    (hn : unitNormal n) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (F j : Fin m → V d) (hj : ∀ i, layerStationary (jump p n) A B U t (F i) (j i))
    (hε : 0 < ε) :
    ∃ c C a b u v, LayerTrial p D A B U t c₁.frac c₂.frac ε F j c C a b u v := by
  let X := fun i => F i + (1-t) • j i
  let Y := fun i => F i - t • j i
  obtain ⟨S,hS⟩ := regular_insert_at hloc hD hA (dual_characterization c₁ p) hr₁ X X hε
  obtain ⟨T,hT⟩ := regular_insert_at hloc hD hB (dual_characterization c₂ p) hr₂ Y Y hε
  obtain ⟨L,k,hL⟩ := reciprocal_lattice hn
  obtain ⟨s⟩ := pack_slabs hd L k ht ht1 hε
  obtain ⟨c,hc⟩ := s.fill hS.inside hT.inside hS.measurable hT.measurable
  obtain ⟨C,hC⟩ := response_exists c p hD
  refine ⟨c,C,s.a,s.b,cubeFrac S,cubeFrac T, s.regular hc hS.regular hT.regular,hC,
    s.covl,s.covr,hS.fraction,hT.fraction,s.fraction hc,?_,?_⟩
  · intro i
    exact s.probe_upper hc hL ht ht1 hC (hj i).1 (hS.upper i) (hT.upper i)
  · intro i
    exact s.probe_lower hc hL ht ht1 hD hC (hj i) (hS.lower i) (hT.lower i)

end Milton.P8
