import Milton.P9.PlanarLane

/-!
# The equilibrated potential for a diagonal release

The load is orthogonal to the prescribed diagonal strain. The signed
pair has normal force p and shear force t in the upper half of a face.
The lower half differs by a small shear. The last negative lane and
the two transverse connectors account for this difference at the vertex.
-/

noncomputable section
namespace Milton.P9.Planar.Diag.Potential
open Milton.Elastic Milton.Bounds Set Filter Topology
open scoped ContDiff InnerProductSpace
variable (g : Size) (e : Pt) (T : V 2)

def p (i : I) := T.val (i,i)
def shear := T.val (0,1)
def lag (i : I) := η g * e i
def moment := g.M * lag g e 0 * p T 0
def load (i : I) (σ : Bool) :=
  (p T i + sgn σ * (shear T - lag g e i * p T i))/2
def fixup (i : I) (β : Bool) :=
  if i = 0 ∧ β = false then moment g e T else 0

def path (i : I) (σ β : Bool) : Pt → ℝ := transverse i (slope g e i σ β)

def via (i : I) (β : Bool) (x : Pt) :=
  load g e T i false * stairs (lane g false) (path g e i false β x) +
  load g e T i true * stairs (lane g true) (path g e i true β x) -
  fixup g e T i β * adjust g (path g e i true β x - g.M)

def side (i : I) (β : Bool) (x : Pt) := via g e T i β x - quad T x

def extra (i : I) (x : Pt) :=
  if i = 0 then
    moment g e T * (1-blend g (x i)) *
      (hinge g (x (perp i) - g.M) - remnant g (x (perp i)))
  else
    moment g e T * remnant g (x i) *
      (blend g (x (perp i) - g.M) - (1-blend g (x (perp i))))

def chart (i : I) (x : Pt) :=
  (1-blend g (x i)) * side g e T i false x +
  blend g (x i) * side g e T i true x + extra g e T i x

def vertex (x : Pt) :=
  -quad T x - moment g e T * (1-blend g (x 0)) * remnant g (x 1)

theorem chart_total (i : I) (x : Pt) :
    quad T x + chart g e T i x =
      via g e T i false x + blend g (x i) * (via g e T i true x - via g e T i false x) +
      extra g e T i x := by
  unfold chart side
  ring

@[fun_prop] theorem path_smooth (i : I) (σ β : Bool) : ContDiff ℝ ∞ (path g e i σ β) :=
  transverse_smooth _ _

@[fun_prop] theorem via_smooth (i : I) (β : Bool) : ContDiff ℝ ∞ (via g e T i β) :=
  ((contDiff_const.mul ((lane_ok g false).stairs_smooth.comp (path_smooth g e i false β))).add
    (contDiff_const.mul ((lane_ok g true).stairs_smooth.comp (path_smooth g e i true β)))).sub
      (contDiff_const.mul ((adjust_smooth g).comp
        ((path_smooth g e i true β).sub contDiff_const)))

@[fun_prop] theorem side_smooth (i : I) (β : Bool) : ContDiff ℝ ∞ (side g e T i β) :=
  (via_smooth g e T i β).sub (quad_smooth T)

@[fun_prop] theorem extra_smooth (i : I) : ContDiff ℝ ∞ (extra g e T i) := by
  unfold extra
  by_cases hi : i = 0 <;> simp only [hi,↓reduceIte] <;> fun_prop

@[fun_prop] theorem chart_smooth (i : I) : ContDiff ℝ ∞ (chart g e T i) := by
  unfold chart
  fun_prop

theorem path_add {e : Pt} (he : ∀ i, |e i| ≤ 1) (i : I) (σ β : Bool)
    {x : Pt} (hx : |x i| ≤ g.w) :
    |path g e i σ β x - x (perp i)| ≤ 1/100 := by
  have hb := mul_le_mul (slope_bound g he i σ β) hx (abs_nonneg _) (by norm_num)
  unfold path transverse
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul]
  unfold Size.w at hb
  linarith [g.tiny]

theorem path_gap {e : Pt} (he : ∀ i, |e i| ≤ 1) (i : I) (σ β : Bool)
    {x : Pt} (hx : |x i| ≤ g.w) {r : ℝ} (hr : |x (perp i)-r| ≤ 1/7) :
    |path g e i σ β x - r| ≤ 1/6 := by
  have hh := abs_sub_le (path g e i σ β x) (x (perp i)) r
  linarith [path_add g he i σ β hx]

theorem work {e : Pt} {T : V 2} (hT : T ∈ (Submodule.span ℝ {diagV e})ᗮ) :
    e 0 * p T 0 + e 1 * p T 1 = 0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right,inner_eq_sum] at hT
  simpa [diagV,Fin.sum_univ_two,p] using hT

theorem moment_alt {e : Pt} {T : V 2} (hT : T ∈ (Submodule.span ℝ {diagV e})ᗮ) :
    g.M * lag g e 1 * p T 1 = -moment g e T := by
  unfold moment lag
  linear_combination (g.M * η g) * (work hT)

theorem load_sum (i : I) : load g e T i false + load g e T i true = p T i := by
  norm_num [load,sgn]
  ring

theorem load_slope (i : I) (β : Bool) :
    load g e T i false * slope g e i false β + load g e T i true * slope g e i true β =
      shear T - (if β then 0 else lag g e i * p T i) := by
  cases β <;> norm_num [load,sgn,slope,lag] <;> ring

end Milton.P9.Planar.Diag.Potential
