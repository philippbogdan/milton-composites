import Milton.P1.Energy

/-!
Only two entries of the rotated flux carry the active coupling. Their
cost varies continuously in L², while the two remaining entries cost a
finite constant divided by M.
-/
noncomputable section
namespace Milton.P1
open MeasureTheory Filter Topology Milton.Transport Milton.Planar
open scoped InnerProductSpace Milton.Transport Classical

variable {s : Set (T 2)}

def mask (hs : MeasurableSet s) (f : H 2) : H 2 :=
  ((Lp.memLp f).indicator hs.nullMeasurableSet).toLp _

theorem coe_mask (hs : MeasurableSet s) (f : H 2) :
    ∀ᵐ x : T 2, mask hs f x = if x ∈ s then f x else 0 :=
  MemLp.coeFn_toLp _

theorem mask_continuous (hs : MeasurableSet s) : Continuous (mask hs) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.mk_one
  intro f g
  rw [dist_eq_norm, dist_eq_norm]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (mask hs f) (mask hs g), Lp.coeFn_sub f g,
    coe_mask hs f, coe_mask hs g] with x a b c d
  simp only [a,b,Pi.sub_apply,c,d]
  by_cases hx : x ∈ s <;> simp [hx]

def activeDual (z x y : ℝ) : ℝ := (x^2 + y^2 + 2*z*x*y)/(1 - z^2)

def activeIntegral (s : Set (T 2)) (f g : H 2) : ℝ :=
  ∫ x : T 2, activeDual (tau (tag s x)) (f x) (g x)

theorem int_active (z : ℝ) (f g : H 2) :
    Integrable (fun x : T 2 => activeDual z (f x) (g x)) :=
  (((int_sq (Lp.memLp f)).add (int_sq (Lp.memLp g))).add
    (int_cross (2*z) (Lp.memLp f) (Lp.memLp g))).div_const _

theorem int_active_tags (hs : MeasurableSet s) (f g : H 2) :
    Integrable (fun x : T 2 => activeDual (tau (tag s x)) (f x) (g x)) :=
  tag_integrable (f := fun i x => activeDual (tau i) (f x) (g x)) hs
    (fun i => int_active (tau i) f g)

def activeL2 (z : ℝ) (f g : H 2) : ℝ :=
  (⟪f,f⟫_ℝ + ⟪g,g⟫_ℝ + 2*z*⟪f,g⟫_ℝ) / (1 - z^2)

theorem activeL2_eq (z : ℝ) (f g : H 2) :
    activeL2 z f g = ∫ x : T 2, activeDual z (f x) (g x) := by
  have hff : Integrable (fun x : T 2 => f x * f x) :=
    int_prod (Lp.memLp f) (Lp.memLp f)
  have hgg : Integrable (fun x : T 2 => g x * g x) :=
    int_prod (Lp.memLp g) (Lp.memLp g)
  have hsum : Integrable (fun x : T 2 => f x * f x + g x * g x) := hff.add hgg
  have hfg : Integrable (fun x : T 2 => f x * g x) :=
    int_prod (Lp.memLp f) (Lp.memLp g)
  simp only [activeL2, activeDual, L2.inner_def, Real.inner_apply, sq, mul_assoc (2*z)]
  rw [integral_div, integral_add hsum (hfg.const_mul (2*z)), integral_add hff hgg,
    integral_const_mul]

theorem activeIntegral_eq (hs : MeasurableSet s) (f g : H 2) :
    activeIntegral s f g =
      activeL2 t (mask hs f) (mask hs g) +
      activeL2 0 (mask hs.compl f) (mask hs.compl g) := by
  rw [activeL2_eq, activeL2_eq, ← integral_add (int_active _ _ _) (int_active _ _ _)]
  apply integral_congr_ae
  filter_upwards [coe_mask hs f, coe_mask hs g, coe_mask hs.compl f,
    coe_mask hs.compl g] with x h₁ h₂ h₃ h₄
  by_cases hx : x ∈ s <;> simp [h₁,h₂,h₃,h₄,tau,tag,hx,activeDual]

theorem activeIntegral_tendsto (hs : MeasurableSet s) {f g : ℕ → H 2} {F G : H 2}
    (hf : Tendsto f atTop (𝓝 F)) (hg : Tendsto g atTop (𝓝 G)) :
    Tendsto (fun n => activeIntegral s (f n) (g n)) atTop (𝓝 (activeIntegral s F G)) := by
  have haux (z : ℝ) {r : Set (T 2)} (hr : MeasurableSet r) :
      Tendsto (fun n => activeL2 z (mask hr (f n)) (mask hr (g n))) atTop
        (𝓝 (activeL2 z (mask hr F) (mask hr G))) := by
    have hu := ((mask_continuous hr).tendsto F).comp hf
    have hv := ((mask_continuous hr).tendsto G).comp hg
    unfold activeL2
    exact (((hu.inner hu).add (hv.inner hv)).add
      ((hu.inner hv).const_mul (2*z))).div_const _
  simp only [activeIntegral_eq hs]
  exact (haux t hs).add (haux 0 hs.compl)

/-- Both active entries of the second pair of columns have mean p. -/
def p : ℝ := (1 - t*f₀) / 2

def atP (f : H 2) : H 2 := Lp.const 2 volume p + f

theorem coe_atP (f : H 2) : ∀ᵐ x : T 2, atP f x = p + f x := by
  filter_upwards [Lp.coeFn_add (Lp.const 2 volume p) f,
    Lp.coeFn_const 2 (volume : Measure (T 2)) p] with x h he
  simp only [atP, h, Pi.add_apply, he, Function.const_apply]

def passive (h : Field 2 2) : ℝ :=
  ∫ x : T 2, (h 0 0 x)^2 + (h 1 1 x)^2

theorem energy_dual_split (hs : MeasurableSet s) (M : ℝ) (h : Field 2 2) :
    energy s (dual M) rotated h =
      passive h / M + activeIntegral s (atP (h 0 1)) (atP (h 1 0)) := by
  have hp : Integrable (fun x : T 2 => (h 0 0 x)^2 + (h 1 1 x)^2) :=
    (int_sq (Lp.memLp (h 0 0))).add (int_sq (Lp.memLp (h 1 1)))
  unfold passive activeIntegral
  rw [← integral_div, ← integral_add (hp.div_const M) (int_active_tags hs _ _)]
  apply integral_congr_ae
  filter_upwards [coe_atP (h 0 1), coe_atP (h 1 0)] with x a b
  simp [a,b,dual,rotated,tag,activeDual,p]

theorem energy_dual_tendsto (hs : MeasurableSet s) (h : Field 2 2) :
    Tendsto (fun M : ℝ => energy s (dual M) rotated h) atTop
      (𝓝 (activeIntegral s (atP (h 0 1)) (atP (h 1 0)))) := by
  simp only [energy_dual_split hs]
  have h₀ : Tendsto (fun M : ℝ => passive h / M) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  simpa only [zero_add] using h₀.add (tendsto_const_nhds (x :=
    activeIntegral s (atP (h 0 1)) (atP (h 1 0))))

end Milton.P1
