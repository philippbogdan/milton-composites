import Milton.P9.PlanarAiry
import Milton.P9.Motion
import Milton.P9.RigidCover

/-!
# From a finite list of compact pieces to a planar frame

The rigid motions have to agree at actual contacts and their translates.
A single periodic neighborhood works for all motions. The closed solid
retains stress supports and leaves room for all joint insertions.
-/

noncomputable section
namespace Milton.P9.Planar
open Milton.Elastic Milton.P8 MeasureTheory Set Filter Topology
open scoped ContDiff InnerProductSpace

variable {J A : Type} {g : Size} {K : J → Set Pt} {q : A → Bar 2} {x : Pt}

/-- A supported point lies on some compact piece or on a bar,
up to translation by a whole period. -/
def Site (g : Size) (K : J → Set Pt) (q : A → Bar 2) (x : Pt) : Prop :=
  (∃ j, x ∈ orbit g.L (K j)) ∨ ∃ a, x ∈ orbit g.L (q a).region

theorem Site.piece (j : J) (hx : x ∈ K j) : Site g K q x :=
  Or.inl ⟨j,subset_orbit _ _ hx⟩

theorem Site.rod (a : A) (hx : x ∈ (q a).region) : Site g K q x :=
  Or.inr ⟨a,subset_orbit _ _ hx⟩

theorem Site.periodic (g : Size) (K : J → Set Pt) (q : A → Bar 2) :
    Milton.Elastic.periodic g.L (Site g K q) := by
  intro n x
  have h (S : Set Pt) := orbit_per g.L S n x
  simp only [Site,h]

theorem Site.add_period (h : Site g K q x) (i : I) : Site g K q (x+g.period i) := by
  rwa [Size.period_eq,Site.periodic g K q]

theorem Site.sub_period (h : Site g K q x) (i : I) : Site g K q (x-g.period i) := by
  have he : x-g.period i+g.period i = x := sub_add_cancel _ _
  have hh : Site g K q (x-g.period i+g.period i) := he.symm ▸ h
  rw [Size.period_eq]
  rwa [Size.period_eq,Site.periodic g K q] at hh

structure Response (g : Size) (K : J → Set Pt) (q : A → Bar 2)
    (H : V 2) (B : ℝ) (y : Field 2) : Prop where
  sm : ContDiff ℝ ∞ y
  per : periodic g.L y
  avg : (∫ x, y x ∂periodMeasure g.L) = H
  div : ∀ x i, divStress y x i = 0
  core : ∀ x ∈ g.core, y x = H
  bound : ∀ x, ‖y x‖ ≤ B
  site : ∀ x, y x ≠ 0 → Site g K q x
  axial : ∀ a, Axial (q a) y

variable {B C : ℝ} {y : Field 2} {H : V 2}

theorem Response.mono (h : Response g K q H B y) (hB : B ≤ C) :
    Response g K q H C y := { h with bound := fun x => (h.bound x).trans hB }

theorem Response.scale (h : Response g K q H B y) (a : ℝ) :
    Response g K q (a • H) (|a| * B) (fun x => a • y x) := by
  refine ⟨(show ContDiff ℝ ∞ (fun _ : Pt => a) from contDiff_const).smul h.sm,fun n x => congrArg (a • ·) (h.per n x),
    by rw [integral_smul,h.avg],?_,fun x hx => congrArg (a • ·) (h.core x hx),
    ?_,?_,fun i => (h.axial i).smul a⟩
  · intro x i
    have he (k : I) :
        partialX k (fun t => (a • y t).val (i,k)) x =
          a*partialX k (fun t => (y t).val (i,k)) x :=
      Milton.P11.partial_const_mul a (contDiff_coeff h.sm i k) _ _
    simpa only [divStress,he,← Finset.mul_sum] using
      (show a * divStress y x i = 0 by rw [h.div,mul_zero])
  · intro x
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h.bound x) (abs_nonneg _)
  · intro x hx
    apply h.site x
    intro hz
    exact hx (by rw [hz,smul_zero])

def Moves (g : Size) (K : J → Set Pt) (q : A → Bar 2) (E : V 2) : Prop :=
  ∃ Y, compatibleMotion g.L K E Y ∧
    ∀ w : Pt → Pt, periodic g.L w → (∀ j, ∀ x ∈ K j, w x + linearPart E x = Y j) →
      ∀ a, (q a).ends E w

structure Layout (g : Size) (K : J → Set Pt) (q : A → Bar 2) [Fintype A] (B : ℝ) : Prop where
  compact : ∀ j, IsCompact (K j)
  center : g.core ⊆ ⋃ j, K j
  count : Fintype.card A ≤ 100*g.n
  radius : ∀ a, (q a).r = g.ρ
  slopes : ∀ a, ‖(q a).b‖ ≤ B
  stay : ∀ a, (q a).region ⊆ shifted g.L (fun _ => g.w)
  far : ∀ a, Disjoint g.core (q a).region
  separate : Pairwise fun a a' => Disjoint (q a).region (q a').region

variable [Fintype J] [Fintype A] {R : Submodule ℝ (V 2)} {δ : ℝ}

omit [Fintype J] in
theorem Layout.core_away (h : Layout g K q B) (hx : x ∈ g.core) (a : A) :
    x ∉ orbit g.L (interior (q a).region) := by
  have hs : x ∈ shifted g.L (fun _ => g.w) := by
    rw [g.shifted_eq]
    apply Size.mem_square.mpr
    intro i
    obtain ⟨h₁,h₂⟩ := Size.mem_square.mp hx i
    exact ⟨h₁,by linarith [g.wpos]⟩
  intro ho
  have hm := (orbit_iff (h.stay a)).mp (orbit_mono interior_subset ho)
  rw [shifted_rep_self hs] at hm
  exact Set.disjoint_left.mp (h.far a) hx hm

structure Network (g : Size) (K : J → Set Pt) (q : A → Bar 2) (R : Submodule ℝ (V 2))
    (B : ℝ) : Prop extends Layout g K q B where
  move : ∀ E ∈ Rᗮ, Moves g K q E
  test : ∀ H ∈ R, ‖H‖ ≤ 1 → ∃ y, Response g K q H B y

omit [Fintype J] in
theorem Network.every (h : Network g K q R B) (hH : H ∈ R) :
    ∃ y, Response g K q H (B*‖H‖) y := by
  have hn : ‖‖H‖⁻¹ • H‖ ≤ 1 := by
    rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_le_one
  obtain ⟨y,hy⟩ := h.test _ (R.smul_mem _ hH) hn
  have he := hy.scale ‖H‖
  rw [abs_of_nonneg (norm_nonneg _),mul_comm] at he
  have hm : ‖H‖ • ‖H‖⁻¹ • H = H := by
    by_cases h₀ : H = 0
    · simp [h₀]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr h₀) _
  rw [hm] at he
  exact ⟨_,he⟩

def Amplitudes (C : ℝ) : Prop :=
  ∀ (q : Bar 2) (H : V 2) (y : Field 2) (B : ℝ), 0 ≤ B →
    (∀ x, ‖y x‖ ≤ B*‖H‖) → Axial q y → q.axial density (C*B) H y

theorem Network.frame (h : Network g K q R B) (hB : 0 ≤ B) (hC : 1 ≤ C)
    (ha : Amplitudes C) (hδ : 100 ≤ δ*g.M) :
    ∃ c, c.lattice = g.L ∧ BarFrame R density (C*B) δ c g.core (fun _ => g.w) q := by
  obtain ⟨U,hu,hp,hsub,hm⟩ := rigid_motion g.L K h.compact
  obtain ⟨c,hl,hf,hcu,hclear,hsolid⟩ :=
    rigid_cover q h.stay (isCompact_iUnion h.compact) hu hp (iUnion_subset hsub)
  have hb : B ≤ C*B := le_mul_of_one_le_left hB hC
  have he : c.avg = periodMeasure g.L := congrArg periodMeasure hl
  refine ⟨c,hl,g.open_core,by rw [hl]; exact g.core_inside,
    fun _ hx => hsolid _ (h.center hx) (h.toLayout.core_away hx),
    by rw [he]; exact g.core_large hδ,hf,by rw [hl]; exact h.stay,h.separate,hclear,
    fun a => (h.slopes a).trans hb,?_,?_,?_⟩
  · rw [hl]
    exact g.radii_small hδ h.count h.radius
  · intro E hE
    obtain ⟨Y,hY,hend⟩ := h.move E hE
    obtain ⟨w,hw,hw',hz,hk⟩ := hm E Y hY
    exact ⟨w,hw,by rw [hl]; exact hw',fun _ hx => hz _ (hcu hx),hend w hw' hk⟩
  · intro H hH
    obtain ⟨y,hy⟩ := h.every hH
    refine ⟨y,hy.sm,by rw [hl]; exact hy.per,by rw [he]; exact hy.avg,hy.div,hy.core,
      fun x => (hy.bound x).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)),?_,
      fun a => ha _ _ _ _ hB hy.bound (hy.axial a)⟩
    intro x hx
    rw [hl]
    rcases hy.site x hx with ⟨j,n,hn⟩|hh
    · by_cases hbar : ∃ a, inBar g.L (q a) x
      · exact Or.inr hbar
      left
      have hh : periodic g.L (fun x => x ∈ c.solid) := hl ▸ c.repeats
      apply (hh n x).mp
      apply hsolid _ (mem_iUnion.mpr ⟨j,hn⟩)
      intro a hz
      have hz' := (orbit_per g.L (interior (q a).region) n x).mp hz
      exact hbar ⟨a,orbit_mono interior_subset hz'⟩
    · exact Or.inr hh

def Available (R : Submodule ℝ (V 2)) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ δ : ℝ, 0 < δ →
    ∃ (g : Size) (J A : Type) (_ : Fintype J) (_ : Fintype A)
      (K : J → Set Pt) (q : A → Bar 2), 100 ≤ δ*g.M ∧ Network g K q R B

theorem Available.bars (h : Available R) : BarsAvailable R := by
  obtain ⟨B,hB,h⟩ := h
  obtain ⟨C,hC,hc⟩ := coefficient_bound
  refine ⟨density,density_smooth,density_support,density_mass,density_first,
    C*B,mul_nonneg (by linarith) hB,fun δ hδ => ?_⟩
  obtain ⟨g,J,A,iJ,iA,K,q,hs,hn⟩ := h δ hδ
  obtain ⟨c,_,he⟩ := hn.frame hB hC hc hs
  exact ⟨A,iA,c,_,_,q,he⟩

end Milton.P9.Planar
