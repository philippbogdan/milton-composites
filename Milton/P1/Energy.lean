import Milton.P1.Tree
import Milton.P1.Fields

/-!
Quadratic energies of real L² fields. All integrals appearing in the
two comparisons are taken on a single probability torus. Integrability
also holds for the pointwise minimum of the two wells.
-/
noncomputable section
namespace Milton.P1
open MeasureTheory Filter Topology Milton.Transport Milton.Planar
open scoped InnerProductSpace Milton.Transport Classical

variable {m : ℕ} {s : Set (T 2)}

def tag (s : Set (T 2)) (x : T 2) : Bool := if x ∈ s then true else false

theorem tag_integrable {f : Bool → T 2 → ℝ} (hs : MeasurableSet s)
    (hf : ∀ i, Integrable (f i)) :
    Integrable (fun x => f (tag s x) x) := by
  have h := Integrable.piecewise hs.nullMeasurableSet
    ((hf true).integrableOn (s := s)) ((hf false).integrableOn (s := sᶜ))
  refine h.congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ s <;> simp [tag, Set.piecewise, hx]

def total (F : X 2 m) (g : Field 2 m) (x : T 2) : X 2 m :=
  fun j i => F j i + g j i x

def L2Entries (V : T 2 → X 2 m) : Prop :=
  ∀ j i, MemLp (fun x => V x j i) 2 volume

theorem total_L2 (F : X 2 m) (g : Field 2 m) : L2Entries (total F g) :=
  fun j i => (memLp_const (F j i)).add (Lp.memLp (g j i))

theorem L2Entries.select (I : Fin 2 → Fin m) {V : T 2 → X 2 m} (h : L2Entries V) :
    L2Entries (fun x j => V x (I j)) := fun j i => h (I j) i

theorem int_prod {f g : T 2 → ℝ} (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    Integrable (fun x => f x * g x) := hf.integrable_mul hg

theorem int_sq {f : T 2 → ℝ} (hf : MemLp f 2 volume) :
    Integrable (fun x => (f x)^2) := by
  simpa only [sq] using int_prod hf hf

theorem int_cross (c : ℝ) {f g : T 2 → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) : Integrable (fun x => c * f x * g x) := by
  simpa only [mul_assoc] using (int_prod hf hg).const_mul c

theorem int_phase (M : ℝ) (i : Bool) {V : T 2 → X 2 2} (h : L2Entries V) :
    Integrable (fun x => phase M i (V x)) := by
  have hp := (((int_sq (h 0 0)).add ((int_sq (h 0 1)).const_mul M)).add
    ((int_sq (h 1 0)).const_mul M)).add (int_sq (h 1 1))
  cases i
  · simp only [phase, Bool.false_eq_true, ite_false, add_zero]
    exact hp
  · exact hp.add (int_cross (2*t) (h 0 0) (h 1 1))

theorem int_dual (M : ℝ) (i : Bool) {Y : T 2 → X 2 2} (h : L2Entries Y) :
    Integrable (fun x => dual M i (Y x)) :=
  (((int_sq (h 0 0)).add (int_sq (h 1 1))).div_const M).add
    ((((int_sq (h 0 1)).add (int_sq (h 1 0))).add
      (int_cross (2*tau i) (h 0 1) (h 1 0))).div_const _)

theorem int_law (M : ℝ) (i : Bool) {V : T 2 → X 2 4} (h : L2Entries V) :
    Integrable (fun x => law M i (V x)) :=
  (int_phase M i (h.select ![0,1])).add (int_dual M i (h.select ![2,3]))

theorem int_wells (M : ℝ) {V : T 2 → X 2 4} (h : L2Entries V) :
    Integrable (fun x => wells (law M) k (V x)) :=
  (int_law M false h).inf ((int_law M true h).add (integrable_const k))

theorem int_selected_phase (hs : MeasurableSet s) (M : ℝ)
    {V : T 2 → X 2 2} (h : L2Entries V) :
    Integrable (fun x => phase M (tag s x) (V x)) :=
  tag_integrable (f := fun i x => phase M i (V x)) hs (fun i => int_phase M i h)

theorem int_selected_dual (hs : MeasurableSet s) (M : ℝ)
    {Y : T 2 → X 2 2} (h : L2Entries Y) :
    Integrable (fun x => dual M (tag s x) (Y x)) :=
  tag_integrable (f := fun i x => dual M i (Y x)) hs (fun i => int_dual M i h)

theorem int_omega {V Y : T 2 → X 2 2} (hV : L2Entries V) (hY : L2Entries Y) :
    Integrable (fun x => omega (V x) (Y x)) :=
  (((int_prod (hV 0 0) (hY 0 1)).sub (int_prod (hV 0 1) (hY 0 0))).add
     (int_prod (hV 1 0) (hY 1 1))).sub (int_prod (hV 1 1) (hY 1 0))

theorem mean_wells_lb {M : ℝ} (hM : 1 ≤ M) (F : X 2 4) (g : Field 2 4) :
    min 0 k ≤ meanEnergy (wells (law M) k) F g := by
  have h : (∫ _ : T 2, min 0 k) = min 0 k := by simp
  rw [← h]
  refine integral_mono (integrable_const _) (int_wells _ (total_L2 F g)) ?_
  intro x
  change min 0 k ≤ wells (law M) k (total F g x)
  rw [assigned_min]
  exact le_min (assigned_lower hM _ _) (assigned_lower hM _ _)

theorem cell_QW_upper {M : ℝ} (hM : 1 ≤ M) {F : X 2 4} {g : Field 2 4}
    (hg : Compatible g) :
    QW (wells (law M) k) F ≤ meanEnergy (wells (law M) k) F g := by
  refine csInf_le ?_ ⟨g,hg,rfl⟩
  refine ⟨min 0 k, ?_⟩
  rintro _ ⟨w,-,rfl⟩
  exact mean_wells_lb hM _ _

/-- The compatible fluctuations in the two columns contribute no work. -/
theorem integral_entry (a b : ℝ) {g h : Col} (hg : g ∈ G 2) (hh : h ∈ G 2)
    (i j : Fin 2) :
    (∫ x : T 2, (a + g i x) * (b + h j x)) = a * b + ⟪g i, h j⟫_ℝ := by
  have he : (∫ x : T 2, (a + g i x) * (b + h j x)) =
      ⟪Lp.const 2 volume a + g i, Lp.const 2 volume b + h j⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (Lp.const 2 volume a) (g i),
      Lp.coeFn_add (Lp.const 2 volume b) (h j),
      Lp.coeFn_const 2 (volume : Measure (T 2)) a,
      Lp.coeFn_const 2 (volume : Measure (T 2)) b] with x h₁ h₂ h₃ h₄
    simp only [Real.inner_apply, h₁,h₂,Pi.add_apply,h₃,h₄,Function.const_apply]
  have hu : ⟪unitField, unitField⟫_ℝ = 1 := by
    rw [unitField, L2.inner_def]
    calc
      _ = ∫ _ : T 2, (1 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_const 2 (volume : Measure (T 2)) (1 : ℝ)] with x hx
        simp only [hx, Function.const_apply, Real.inner_apply, mul_one]
      _ = _ := by simp
  rw [he, constant_eq, constant_eq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    hu, gradient_zero hh, real_inner_comm unitField, gradient_zero hg]
  ring

theorem cell_pairing (F Y : X 2 2) {g h : Field 2 2} (hg : Compatible g)
    (hh : Compatible h) :
    (∫ x : T 2, omega (total F g x) (total Y h x)) = omega F Y := by
  have a₁ := int_prod (total_L2 F g 0 0) (total_L2 Y h 0 1)
  have a₂ := int_prod (total_L2 F g 0 1) (total_L2 Y h 0 0)
  have a₃ := int_prod (total_L2 F g 1 0) (total_L2 Y h 1 1)
  have a₄ := int_prod (total_L2 F g 1 1) (total_L2 Y h 1 0)
  unfold omega
  refine (integral_sub ((a₁.sub a₂).add a₃) a₄).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (a₁.sub a₂) a₃]
  simp only [Pi.sub_apply, integral_sub a₁ a₂]
  simp only [total, integral_entry _ _ (hg 0) (hh 0), integral_entry _ _ (hg 1) (hh 1),
    gradient_pairing (hg 0) (hh 0), gradient_pairing (hg 1) (hh 1)]
  ring

theorem cell_primal_le {M : ℝ} (hM : 1 ≤ M) (s : Set (T 2)) (F : X 2 2)
    {g : Field 2 2} (hg : Compatible g) :
    cellPower s (phase M) F ≤ energy s (phase M) F g := by
  refine csInf_le ?_ ⟨g,hg,rfl⟩
  refine ⟨0, ?_⟩
  rintro _ ⟨w,-,rfl⟩
  exact integral_nonneg (fun _ => phase_nonneg hM _ _)

theorem cell_complementary {M : ℝ} (hM : 1 ≤ M) (hs : MeasurableSet s)
    (F Y : X 2 2) {h : Field 2 2} (hh : Compatible h) :
    2 * omega F Y - energy s (dual M) Y h ≤ cellPower s (phase M) F := by
  refine le_csInf ⟨_, 0, fun _ => (G 2).zero_mem, rfl⟩ ?_
  rintro _ ⟨g,hg,rfl⟩
  rw [sub_le_iff_le_add, ← cell_pairing F Y hg hh, ← integral_const_mul]
  have he := int_selected_phase hs M (total_L2 F g)
  have hd := int_selected_dual hs M (total_L2 Y h)
  refine le_trans ?_ (le_of_eq (integral_add he hd))
  exact integral_mono ((int_omega (total_L2 F g) (total_L2 Y h)).const_mul 2) (he.add hd)
    (fun x => complementary hM (tag s x) _ _)

end Milton.P1
