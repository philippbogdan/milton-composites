import Milton.Common.Supports

/-!
Interpolation by mixtures and recovery of every closed shear section.
Only the inequalities at a common mixture are needed. In particular no
choice of an isotropic mixture continuous in the proportions is required.
-/
noncomputable section
namespace Milton.Bounds
open Set

variable {R : Set Plane} {H : Sign → Sign → ℝ → ℝ}

/-- A compact coordinate image with a strictly intermediate point
between any two distinct values has no gaps. -/
private theorem no_gap (hc : IsCompact R) {f : Plane → ℝ} (hf : Continuous f)
    (hm : ∀ p ∈ R, ∀ q ∈ R, f p < f q → ∃ z ∈ R, f p < f z ∧ f z < f q)
    {x : ℝ} {u v : Plane} (hu : u ∈ R) (hv : v ∈ R) (hl : f u ≤ x) (hr : x ≤ f v) :
    ∃ z ∈ R, f z = x := by
  obtain ⟨p,⟨hp,hp'⟩,hmax⟩ :=
    (hc.inter_right (isClosed_le hf (continuous_const (y := x)))).exists_isMaxOn
      ⟨u,hu,hl⟩ hf.continuousOn
  obtain ⟨q,⟨hq,hq'⟩,hmin⟩ :=
    (hc.inter_right (isClosed_le (continuous_const (y := x)) hf)).exists_isMinOn
      ⟨v,hv,hr⟩ hf.continuousOn
  rcases (show f p ≤ x from hp').eq_or_lt with h|h
  · exact ⟨p,hp,h⟩
  obtain ⟨z,hz,h₁,h₂⟩ := hm p hp q hq (h.trans_le hq')
  rcases le_total (f z) x with hle | hge
  · exact False.elim (h₁.not_ge (hmax ⟨hz,hle⟩))
  · exact False.elim (h₂.not_ge (hmin ⟨hz,hge⟩))

private theorem strict_between {x y z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) (h : x < y)
    (hb : ∀ σ, power σ z ≤ (1/2) * power σ x + (1-1/2) * power σ y) :
    x < z ∧ z < y := by
  constructor
  · apply (inv_lt_inv₀ hz hx).mp
    have hh := (inv_lt_inv₀ hy hx).mpr h
    have h' := hb .minus
    simp only [power] at h'
    linarith
  · have h' := hb .plus
    simp only [power] at h'
    linarith

theorem fill_fst (hc : IsCompact R) (hp : Positive R) (hm : Blends R)
    {x : ℝ} {u v : Plane} (hu : u ∈ R) (hv : v ∈ R)
    (hl : u.1 ≤ x) (hr : x ≤ v.1) : ∃ z ∈ R, z.1 = x := by
  refine no_gap hc continuous_fst ?_ hu hv hl hr
  intro p hu q hv h
  obtain ⟨z,hz,hb⟩ := hm p hu q hv (1/2) ⟨by norm_num,by norm_num⟩
  exact ⟨z,hz, strict_between (hp _ hu).1 (hp _ hv).1 (hp _ hz).1 h
    (fun σ => (hb σ).1)⟩

theorem fill_snd (hc : IsCompact R) (hp : Positive R) (hm : Blends R)
    {y : ℝ} {u v : Plane} (hu : u ∈ R) (hv : v ∈ R)
    (hl : u.2 ≤ y) (hr : y ≤ v.2) : ∃ z ∈ R, z.2 = y := by
  refine no_gap hc continuous_snd ?_ hu hv hl hr
  intro p hu q hv h
  obtain ⟨z,hz,hb⟩ := hm p hu q hv (1/2) ⟨by norm_num,by norm_num⟩
  exact ⟨z,hz, strict_between (hp _ hu).2 (hp _ hv).2 (hp _ hz).2 h
    (fun σ => (hb σ).2)⟩

def sectionAt (R : Set Plane) (a : ℝ) := {p | p ∈ R ∧ p.1 = a}

theorem compact_sectionAt (hc : IsCompact R) (a : ℝ) :
    IsCompact (sectionAt R a) :=
  hc.inter_right (isClosed_eq continuous_fst continuous_const)

theorem blends_sectionAt (hp : Positive R) (hm : Blends R) (a : ℝ) :
    Blends (sectionAt R a) := by
  rintro p ⟨hp₀,hp₁⟩ q ⟨hq₀,hq₁⟩ t ht
  obtain ⟨z,hz,hb⟩ := hm p hp₀ q hq₀ t ht
  refine ⟨z,⟨hz,?_⟩,hb⟩
  have ha : 0 < a := hp₁ ▸ (hp p hp₀).1
  have h (σ) : power σ z.1 ≤ power σ a := by
    have hs := (hb σ).1
    rw [hp₁,hq₁] at hs
    linarith
  exact le_antisymm (h .plus) ((inv_le_inv₀ (hp z hz).1 ha).mp (h .minus))

private def level (R : Set Plane) (η : Sign) (v : ℝ) :=
  {p | p ∈ R ∧ power η p.2 ≤ v}

private theorem compact_level (hc : IsCompact R) (hp : Positive R)
    (η : Sign) {v : ℝ} (hv : 0 < v) : IsCompact (level R η v) := by
  cases η with
  | plus => exact hc.inter_right (isClosed_le continuous_snd continuous_const)
  | minus =>
    have he : level R .minus v = R ∩ {p | v⁻¹ ≤ p.2} := by
      ext p
      exact and_congr_right fun h => inv_le_comm₀ (hp p h).2 hv
    rw [he]
    exact hc.inter_right (isClosed_le continuous_const continuous_snd)

private theorem blends_level (hm : Blends R) (η : Sign) (v : ℝ) :
    Blends (level R η v) := by
  rintro p ⟨hp,hp'⟩ q ⟨hq,hq'⟩ t ht
  obtain ⟨z,hz,hb⟩ := hm p hp q hq t ht
  refine ⟨z,⟨hz,(hb η).2.trans ?_⟩,hb⟩
  have h := add_le_add (mul_le_mul_of_nonneg_left hp' ht.1)
    (mul_le_mul_of_nonneg_left hq' (sub_nonneg.mpr ht.2))
  linarith

theorem signed_minimum_isLUB (hc : IsCompact R) (hp : Positive R) (hm : Blends R)
    (hh : Supports R H) (η : Sign) {a b : ℝ} (hx : (a,b) ∈ R)
    (hb : ∀ y, (a,y) ∈ R → power η b ≤ power η y) :
    IsLUB (cuts H η a) (power η b) := by
  constructor
  · rintro _ ⟨ε,r,hr,rfl⟩
    have ht : H ε η r ≤ r * power ε a + power η b :=
      (hh ε η r hr).1 (mem_image_of_mem _ hx)
    linarith
  · intro v hv
    have h (ε) : ∃ p ∈ R, power ε p.1 ≤ power ε a ∧ power η p.2 ≤ v :=
      dominates_of_supports hc hp hm hh hx ε η
        (fun r hr => hv ⟨ε,r,hr,rfl⟩)
    obtain ⟨p,hp₀,hp₁,hp₂⟩ := h .plus
    obtain ⟨q,hq₀,hq₁,hq₂⟩ := h .minus
    have hv' := (power_pos η (hp _ hp₀).2).trans_le hp₂
    have ha := (hp _ hx).1
    have hq : a ≤ q.1 := (inv_le_inv₀ (hp _ hq₀).1 ha).mp hq₁
    obtain ⟨⟨x,y⟩,⟨hxy,hy⟩,he⟩ := fill_fst (compact_level hc hp η hv')
      (fun z hz => hp _ hz.1) (blends_level hm η v)
      (u := p) (v := q) ⟨hp₀,hp₂⟩ ⟨hq₀,hq₂⟩ hp₁ hq
    change x = a at he
    subst x
    exact (hb y hxy).trans hy

/-- In eigenvalue coordinates the two extrema are the supremum of
the positive-sign cuts and the reciprocal of the negative-sign one. -/
theorem signed_section (hc : IsCompact R) (hp : Positive R) (hm : Blends R)
    (hh : Supports R H) {a b : ℝ} (hx : (a,b) ∈ R) :
    ∃ L : Sign → ℝ, (∀ η, 0 < L η ∧ IsLUB (cuts H η a) (L η)) ∧
      L .plus ≤ (L .minus)⁻¹ ∧
      ∀ y, (a,y) ∈ R ↔ y ∈ Icc (L .plus) (L .minus)⁻¹ := by
  have hs := compact_sectionAt hc a
  have hmin (η : Sign) : ∃ y : ℝ, (a,y) ∈ R ∧
      ∀ z, (a,z) ∈ R → power η y ≤ power η z := by
    obtain ⟨⟨x,y⟩,⟨hxy,hxa⟩,hy⟩ := hs.exists_isMinOn ⟨(a,b),hx,rfl⟩
      ((hp.second η).mono (fun _ h => h.1))
    change x = a at hxa
    subst x
    exact ⟨y,hxy,fun z hz => hy (show (a,z) ∈ sectionAt R a from ⟨hz,rfl⟩)⟩
  choose Y hY hminY using hmin
  refine ⟨fun η => power η (Y η),
    fun η => ⟨power_pos η (hp _ (hY η)).2, signed_minimum_isLUB hc hp hm hh η
      (hY η) (hminY η)⟩,?_⟩
  change Y .plus ≤ ((Y .minus)⁻¹)⁻¹ ∧
    ∀ y, (a,y) ∈ R ↔ y ∈ Icc (Y .plus) ((Y .minus)⁻¹)⁻¹
  rw [inv_inv]
  refine ⟨hminY .plus _ (hY .minus), fun y => ?_⟩
  constructor
  · intro hy
    exact ⟨hminY .plus _ hy, (inv_le_inv₀ (hp _ (hY .minus)).2 (hp _ hy).2).mp
      (hminY .minus _ hy)⟩
  · intro hy
    obtain ⟨⟨x,z⟩,⟨hxz,hxa⟩,hzy⟩ := fill_snd hs (fun _ h => hp _ h.1)
      (blends_sectionAt hp hm a) (u := (a,Y .plus)) (v := (a,Y .minus))
      ⟨hY .plus,rfl⟩ ⟨hY .minus,rfl⟩ hy.1 hy.2
    change x = a at hxa
    change z = y at hzy
    rwa [hxa,hzy] at hxz

end Milton.Bounds
