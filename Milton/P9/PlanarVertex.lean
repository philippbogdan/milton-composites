import Milton.P9.PlanarPotential

/-! Agreement of the local potentials at the four corners. The signed
adjustment corrects the force moment at the end of the vertical face.
Both expressions then give a single function on the vertex square. -/

noncomputable section
namespace Milton.P9.Planar.Diag.Potential
open Milton.Elastic Milton.Bounds Set Filter Topology
open scoped ContDiff InnerProductSpace
variable (g : Size) {e : Pt} (T : V 2) {x : Pt}

theorem stairs_flat (σ : Bool) (k : ℕ) {t : ℝ} (ht : |t-k| ≤ 1/6) :
    stairs (lane g σ) t = k*t-(k:ℝ)^2/2 := by
  have hh : -1/6 ≤ t-↑(k:ℤ) ∧ t-↑(k:ℤ) ≤ 7/6 := by
    rw [abs_le] at ht
    push_cast
    constructor <;> linarith
  rw [(lane_ok g σ).stairs_formula k hh.1 hh.2]
  push_cast
  rw [(lane_ok g σ).low _ (abs_le.mp ht).2,add_zero]

theorem side_front (he : ∀ i, |e i| ≤ 1) (i : I) (β : Bool)
    (hx : |x i| ≤ g.w) (hr : |x (perp i)| ≤ 1/7) :
    side g e T i β x = -quad T x := by
  have h (σ : Bool) := path_gap g he i σ β hx (r := 0) (by simpa using hr)
  have f (σ : Bool) : stairs (lane g σ) (path g e i σ β x) = 0 := by
    simpa using stairs_flat g σ 0 (by simpa using h σ)
  have ht : path g e i true β x - g.M ≤ -3/10 := by
    linarith [(abs_le.mp (h true)).2,g.two]
  simp [side,via,f,adjust_low g ht]

theorem quad_step (i : I) (x : Pt) :
    quad T (x-g.period (perp i)) =
      quad T x - p T i*(g.M*x (perp i)-g.M^2/2) + g.M*shear T*x i := by
  rw [quad_eq T i,quad_eq T i]
  simp [Size.period,xy,p,shear]
  ring

theorem side_back (he : ∀ i, |e i| ≤ 1) (i : I) (β : Bool)
    (hx : |x i| ≤ g.w) (hr : |x (perp i)-g.M| ≤ 1/7) :
    side g e T i β x =
      -quad T (x-g.period (perp i)) +
      (if β then 0 else g.M*lag g e i*p T i*x i) -
      fixup g e T i β * (path g e i true β x - g.M) := by
  have h (σ : Bool) := path_gap g he i σ β hx hr
  have f (σ : Bool) : stairs (lane g σ) (path g e i σ β x) =
      g.M * path g e i σ β x - g.M^2/2 := stairs_flat g σ g.n (h σ)
  have ht : -1/5 ≤ path g e i true β x - g.M := by linarith [(abs_le.mp (h true)).1]
  rw [side,via,f,f,adjust_high g ht,quad_step]
  have h₁ := load_sum g e T i
  have h₂ := load_slope g e T i β
  unfold path transverse
  cases β <;> simp only [Bool.false_eq_true,↓reduceIte] at h₂ ⊢ <;>
    linear_combination (g.M*x (perp i)-g.M^2/2) * h₁ - (g.M*x i) * h₂

theorem vertex_front (he : ∀ i, |e i| ≤ 1) (i : I)
    (hx : |x i| ≤ g.w) (hr : |x (perp i)| ≤ 1/7) :
    chart g e T i x = vertex g e T x := by
  have ht : x (perp i) - g.M ≤ g.a := by linarith [(abs_le.mp hr).2,g.two,g.pos]
  rw [chart,side_front g T he i false hx hr,side_front g T he i true hx hr]
  unfold vertex extra
  rcases (show i = 0 ∨ i = 1 from dir_cases 0 i) with rfl|rfl
  · have hz : hinge g (x 1-g.M) = 0 := hinge_low g ht
    simp [hz]
    ring
  · have hz : blend g (x 0-g.M) = 0 := blend_low g ht
    simp [hz]
    ring

theorem vertex_back {T : V 2} (he : ∀ i, |e i| ≤ 1)
    (hT : T ∈ (Submodule.span ℝ {diagV e})ᗮ) (i : I)
    (hx : |x i| ≤ g.w) (hr : |x (perp i)-g.M| ≤ 1/7) :
    chart g e T i x = vertex g e T (x-g.period (perp i)) := by
  have ht : 2*g.a ≤ x (perp i) := by linarith [(abs_le.mp hr).1,g.two,g.tiny]
  rw [chart,side_back g T he i false hx hr,side_back g T he i true hx hr]
  unfold vertex extra fixup
  rcases (show i = 0 ∨ i = 1 from dir_cases 0 i) with rfl|rfl
  · have hz : remnant g (x 1) = 0 := remnant_high g ht
    simp [hz,Size.period,xy,path,transverse,slope,sgn]
    unfold remnant moment
    ring
  · have hz : blend g (x 0) = 1 := blend_high g ht
    simp [hz,Size.period,xy,moment_alt g hT]
    linear_combination -(moment g e T) * blend_compl g (x 1)

theorem corners {T : V 2} (he : ∀ i, |e i| ≤ 1)
    (hT : T ∈ (Submodule.span ℝ {diagV e})ᗮ) :
    g.Corners (chart g e T) (vertex g e T) := by
  intro i k x hx hr
  have hw : g.w ≤ 1/7 := by unfold Size.w; linarith [g.tiny]
  cases k
  · rw [Size.move_no] at hr ⊢
    exact vertex_front g T he i hx (hr.trans hw)
  · rw [Size.move_yes] at hr ⊢
    apply vertex_back g he hT i hx
    simpa [Size.period] using hr.trans hw

end Milton.P9.Planar.Diag.Potential
