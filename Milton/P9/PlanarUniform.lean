import Milton.P9.PlanarJets

/-!
# Calculus for families of charts

An index may include the load, the period size, a face, a tile and the
point of evaluation. Smooth scalar profiles need only be controlled
where they are evaluated. Their arguments can grow with the period.
-/
noncomputable section
namespace Milton.P9.Planar
open Milton.Elastic Milton.P11 Set Filter Topology
open scoped ContDiff

def linearArg (i : I) (a b c : ℝ) (x : Pt) := a*x i+b*x (perp i)+c

@[fun_prop] theorem linearArg_smooth (i : I) (a b c : ℝ) :
    ContDiff ℝ ∞ (linearArg i a b c) := by
  unfold linearArg
  fun_prop

theorem partial_linearArg (i : I) (a b c : ℝ) (j : I) (x : Pt) :
    partialX j (linearArg i a b c) x = if j=i then a else b := by
  have hs (k : I) : ContDiff ℝ ∞ (fun z : Pt => z k) := by fun_prop
  unfold linearArg
  rw [partialX_add ((contDiff_const.mul (hs _)).add (contDiff_const.mul (hs _))) contDiff_const,
    partialX_add (contDiff_const.mul (hs _)) (contDiff_const.mul (hs _)),
    partial_const_mul _ (hs _),partial_const_mul _ (hs _),partialX_const,
    partial_coord,partial_coord]
  rcases dir_cases i j with hj|hj <;> rw [hj] <;> simp

theorem linearArg_derivatives (i : I) {a b : ℝ} (c : ℝ) (x : Pt)
    {B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) :
    (∀ j, |partialX j (linearArg i a b c) x| ≤ B) ∧
    (∀ j k, |partialX j (partialX k (linearArg i a b c)) x| ≤ B) := by
  constructor
  · intro j
    rw [partial_linearArg]
    split <;> assumption
  · intro j k
    have he := funext (partial_linearArg i a b c k)
    rw [he,partialX_const,abs_zero]
    exact (abs_nonneg _).trans ha

structure Scalar (F : ℝ → ℝ) (S : Set ℝ) : Prop where
  sm : ContDiff ℝ ∞ F
  bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ S,
    |F t| ≤ C ∧ |deriv F t| ≤ C ∧ |deriv (deriv F) t| ≤ C

namespace Scalar
variable {F : ℝ → ℝ} {S T : Set ℝ}

theorem restrict (h : Scalar F S) (ht : T ⊆ S) : Scalar F T := by
  obtain ⟨C,hC,hf⟩ := h.bound
  exact ⟨h.sm,C,hC,fun t ht' => hf t (ht ht')⟩

theorem compact (hf : ContDiff ℝ ∞ F) (hs : IsCompact S) : Scalar F S := by
  let p := fun t => |F t| + |deriv F t| + |deriv (deriv F) t|
  have hp : Continuous p := (hf.continuous.abs.add (smooth_deriv hf).continuous.abs).add
    (smooth_deriv (smooth_deriv hf)).continuous.abs
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hp.continuousOn
  refine ⟨hf,max 1 C,le_max_left _ _,fun t ht => ?_⟩
  have hh := (hC t ht).trans (le_max_right (1:ℝ) C)
  rw [Real.norm_eq_abs] at hh
  have hl := (le_abs_self _).trans hh
  unfold p at hl
  refine ⟨?_,?_,?_⟩ <;>
    linarith only [hl,abs_nonneg (F t),abs_nonneg (deriv F t),abs_nonneg (deriv (deriv F) t)]

theorem constant_out (hf : ContDiff ℝ ∞ F) (l r : ℝ)
    (h : ∀ t ∈ S, t ∉ Icc l r → ∃ v : ℝ, |v| ≤ 1 ∧ F =ᶠ[𝓝 t] fun _ => v) :
    Scalar F S := by
  obtain ⟨C,hC,hk⟩ := (compact hf (isCompact_Icc (a := l) (b := r))).bound
  refine ⟨hf,C,hC,fun t ht => ?_⟩
  by_cases hx : t ∈ Icc l r
  · exact hk t hx
  obtain ⟨v,hv,he⟩ := h t ht hx
  have hd : deriv F =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [he.deriv] with y hy
    rw [hy,deriv_const]
  rw [he.self_of_nhds,hd.self_of_nhds,hd.deriv_eq,deriv_const,abs_zero]
  exact ⟨hv.trans hC,by linarith,by linarith⟩

theorem left {l : ℝ} (hf : ContDiff ℝ ∞ F) (hh : ∀ t ≤ l, F t = 0) (r : ℝ) :
    Scalar F (Iic r) := by
  apply constant_out hf l r
  intro t ht hn
  have he : t < l := lt_of_not_ge fun hx => hn ⟨hx,ht⟩
  exact ⟨0,by norm_num,(gt_mem_nhds he).mono fun y hy => hh y hy.le⟩

theorem right {r : ℝ} (hf : ContDiff ℝ ∞ F) (hh : ∀ t ≥ r, F t = 0) (l : ℝ) :
    Scalar F (Ici l) := by
  apply constant_out hf l r
  intro t ht hn
  have he : r < t := lt_of_not_ge fun hx => hn ⟨ht,hx⟩
  exact ⟨0,by norm_num,(lt_mem_nhds he).mono fun y hy => hh y hy.le⟩

theorem tails {l r v : ℝ} (hf : ContDiff ℝ ∞ F) (hl : ∀ t ≤ l, F t = 0)
    (hr : ∀ t ≥ r, F t = v) (hv : |v| ≤ 1) : Scalar F univ := by
  apply constant_out hf l r
  intro t _ hn
  rcases lt_or_ge t l with he|he
  · exact ⟨0,by norm_num,(gt_mem_nhds he).mono fun y hy => hl y hy.le⟩
  · have he' : r < t := lt_of_not_ge fun hx => hn ⟨he,hx⟩
    exact ⟨v,hv,(lt_mem_nhds he').mono fun y hy => hr y hy.le⟩

theorem lane (h : Lane F) : Scalar (correction F) univ := by
  obtain ⟨C,hC,hf⟩ := h.correction_bounds
  refine ⟨h.correction_smooth,max 1 C,le_max_left _ _,fun t _ => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hf t
  exact ⟨h₁.trans (le_max_right _ _),h₂.trans (le_max_right _ _),h₃.trans (le_max_right _ _)⟩

end Scalar

variable {D : Type}
def Limited (u : D → ℝ) : Prop := ∃ B : ℝ, 1 ≤ B ∧ ∀ j, |u j| ≤ B
def Controlled (X : D → Pt) (f : D → Pt → ℝ) : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ j, Jet B (f j) (X j)

namespace Limited

variable {a b : D → ℝ}

theorem of_bound {B : ℝ} (h : ∀ j, |a j| ≤ B) : Limited a :=
  ⟨max 1 B,le_max_left _ _,fun j => (h j).trans (le_max_right _ _)⟩

theorem const (v : ℝ) : Limited (fun _ : D => v) :=
  of_bound (fun _ => le_refl |v|)

theorem add (ha : Limited a) (hb : Limited b) : Limited (fun j => a j + b j) := by
  obtain ⟨A,_,h₁⟩ := ha
  obtain ⟨B,_,h₂⟩ := hb
  exact of_bound (fun j => (abs_add_le _ _).trans (add_le_add (h₁ j) (h₂ j)))

theorem sub (ha : Limited a) (hb : Limited b) : Limited (fun j => a j - b j) := by
  obtain ⟨A,_,h₁⟩ := ha
  obtain ⟨B,_,h₂⟩ := hb
  exact of_bound (fun j => (abs_sub _ _).trans (add_le_add (h₁ j) (h₂ j)))

theorem mul (ha : Limited a) (hb : Limited b) : Limited (fun j => a j * b j) := by
  obtain ⟨A,ha,h₁⟩ := ha
  obtain ⟨B,_,h₂⟩ := hb
  apply of_bound (B := A*B)
  intro j
  rw [abs_mul]
  exact mul_le_mul (h₁ j) (h₂ j) (abs_nonneg _) (by linarith)

theorem neg (ha : Limited a) : Limited (fun j => -a j) := by
  obtain ⟨A,hA,h⟩ := ha
  exact ⟨A,hA,fun j => by rw [abs_neg]; exact h j⟩

theorem on (ha : Limited a) (X : D → Pt) : Controlled X (fun j _ => a j) := by
  obtain ⟨A,hA,h⟩ := ha
  exact ⟨A,hA,fun j => Jet.constant hA (h j) _⟩

end Limited

namespace Controlled
variable {X : D → Pt} {f g : D → Pt → ℝ} {i : I}

theorem const (X : D → Pt) (v : ℝ) : Controlled X (fun _ _ => v) :=
  (Limited.const v).on X

theorem coord (h : Limited (fun j => X j i)) : Controlled X (fun _ y => y i) := by
  obtain ⟨B,hB,h⟩ := h
  exact ⟨B,hB,fun j => Jet.coord i hB (h j)⟩

theorem add (h : Controlled X f) (k : Controlled X g) : Controlled X (fun j y => f j y+g j y) := by
  obtain ⟨B,hB,h⟩ := h
  obtain ⟨C,hC,k⟩ := k
  exact ⟨_,by linarith,fun j => (h j).add (k j)⟩

theorem sub (h : Controlled X f) (k : Controlled X g) : Controlled X (fun j y => f j y-g j y) := by
  obtain ⟨B,hB,h⟩ := h
  obtain ⟨C,hC,k⟩ := k
  exact ⟨_,by linarith,fun j => (h j).sub (k j)⟩

theorem mul (h : Controlled X f) (k : Controlled X g) : Controlled X (fun j y => f j y*g j y) := by
  obtain ⟨B,hB,h⟩ := h
  obtain ⟨C,hC,k⟩ := k
  exact ⟨_,by nlinarith,fun j => (h j).mul (k j)⟩

theorem cong (h : Controlled X f) (he : ∀ j x, g j x = f j x) : Controlled X g := by
  rwa [show g = f from funext fun j => funext (he j)]

theorem localize (h : Controlled X f) (hg : ∀ j, ContDiff ℝ ∞ (g j))
    (he : ∀ j, g j =ᶠ[𝓝 (X j)] f j) : Controlled X g := by
  obtain ⟨B,hB,h⟩ := h
  exact ⟨B,hB,fun j => (h j).congr (hg j) (he j)⟩

theorem weighted {a : D → ℝ} (ha : Limited a) (hb : Limited (fun j => a j * X j i)) :
    Controlled X (fun j y => a j * y i) := by
  obtain ⟨A,hA,ha⟩ := ha
  obtain ⟨B,hB,hb⟩ := hb
  have hs : ContDiff ℝ ∞ (fun z : Pt => z i) := by fun_prop
  refine ⟨A+B,by linarith,fun j =>
    ⟨contDiff_const.mul hs,by linarith,(hb j).trans (by linarith),?_,?_⟩⟩
  · intro k
    rw [partial_const_mul _ hs,partial_coord]
    split <;> simp only [mul_one,mul_zero,abs_zero] <;> linarith [ha j]
  · intro k l
    have he := funext (partial_coord i l)
    rw [partial_scale₂ _ hs,he,partialX_const,mul_zero,abs_zero]
    linarith

theorem scalar {F : ℝ → ℝ} {S : Set ℝ} (hf : Scalar F S) (i : I)
    {a b : D → ℝ} (ha : Limited a) (hb : Limited b) (c : D → ℝ)
    (ht : ∀ j, linearArg i (a j) (b j) (c j) (X j) ∈ S) :
    Controlled X (fun j y => F (linearArg i (a j) (b j) (c j) y)) := by
  obtain ⟨A,hA,ha⟩ := ha
  obtain ⟨B,hB,hb⟩ := hb
  obtain ⟨C,hC,h⟩ := hf.bound
  have hL := one_le_mul_of_one_le_of_one_le hC (show 1 ≤ A+B by linarith)
  have hL' := one_le_mul_of_one_le_of_one_le hL (show 1 ≤ A+B by linarith)
  refine ⟨C+C*(A+B)+(C*(A+B)+C*(A+B)*(A+B)),by linarith,fun j => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := h _ (ht j)
  obtain ⟨hd,he⟩ := linearArg_derivatives i (c j) (X j)
    ((ha j).trans (by linarith : A ≤ A+B)) ((hb j).trans (by linarith : B ≤ A+B))
  exact Jet.comp hf.sm hC h₁ h₂ h₃ (linearArg_smooth _ _ _ _) (by linarith) hd he

theorem shift {F : ℝ → ℝ} {S : Set ℝ} (hf : Scalar F S) (i : I) (c : D → ℝ)
    (ht : ∀ j, X j i - c j ∈ S) :
    Controlled X (fun j y => F (y i - c j)) := by
  have he := scalar (X := X) hf i (Limited.const 1) (Limited.const 0) (fun j => -c j)
    (fun j => by simpa [linearArg,sub_eq_add_neg] using ht j)
  exact he.cong (fun _ _ => by simp [linearArg,sub_eq_add_neg])

theorem ridge {D₀ : ℝ → ℝ} (hf : Lane D₀) (i : I) {d : D → ℝ} (hd : Limited d) :
    Controlled X (fun j y => correction D₀ (transverse i (d j) y)) := by
  have he := scalar (X := X) (Scalar.lane hf) i hd.neg (Limited.const 1) (fun _ => 0)
    (fun _ => Set.mem_univ _)
  exact he.cong fun j x => by
    congr 1
    unfold transverse linearArg
    ring

end Controlled
end Milton.P9.Planar
