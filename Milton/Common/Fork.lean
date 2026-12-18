import Milton.Common.TreeJumps
import Milton.Common.ForkSupport

/-!
The four-rectangle bound holds for fractional assignment at every fork.
This proof transports a lower bound from each pair of children back to
its parent. The coefficient of the diagonal term omitted in assigning a
fork to just one coordinate is nonnegative.
-/

noncomputable section
namespace Milton.Fork

/-- Squared cofactors at the leaves, with a variance allowance at each parent. -/
def N (f y z : ℝ) : ℝ :=
  (y+3*z+44)^2 + (y-3*z+28)^2 + 18*625*f*(1-f)

def potential (f y z : ℝ) : ℝ := 2213*B (25*f-11-y-z) y z - 20*N f y z

/-- The score with inherited values y,z and the subtree moments u,v,w. -/
def score (f u v w y z : ℝ) : ℝ :=
  (1-f)*(y-3*z+3)^2 + f*(y+3*z-6)^2 +
  (175+300*z)*u + (5175+300*y)*v + 7500*w

private theorem cofactor (a b c : ℝ) :
    2213 * (20*|a*b|) - 20*(b^2+c^2) ≤ 24486845*a^2 := by
  rw [abs_mul]
  nlinarith only [sq_nonneg (2213*|a|-2*|b|), sq_abs a, sq_abs b, sq_nonneg c]

private theorem terminal_zero (y z : ℝ) :
    potential 0 y z ≤ 24486845*score 0 0 0 0 y z := by
  rw [potential, terminal (Or.inl (by ring)), N, score,
    show P (25*0-11-y-z) y z = (y-3*z+3)*(y+3*z+44) from by unfold P; ring]
  linarith only [cofactor (y-3*z+3) (y+3*z+44) (y-3*z+28)]

private theorem terminal_one (y z : ℝ) :
    potential 1 y z ≤ 24486845*score 1 0 0 0 y z := by
  rw [potential, terminal (Or.inr (by ring)), N, score,
    show P (25*1-11-y-z) y z = (y+3*z-6)*(y-3*z+28) from by unfold P; ring]
  linarith only [cofactor (y+3*z-6) (y-3*z+28) (y+3*z+44)]

private theorem potX (f y z : ℝ) :
    ∃ a, ∀ c : ℝ, potential f y z + a*(c-f) ≤ potential c y z := by
  obtain ⟨u,hu⟩ := alongX (25*f-11-y-z) y z
  refine ⟨2213*25*u - 20*11250*(1-2*f), fun c => ?_⟩
  specialize hu (25*(c-f))
  rw [show 25*f-11-y-z+25*(c-f) = 25*c-11-y-z from by ring] at hu
  unfold potential N
  linarith only [hu, sq_nonneg (c-f)]

private theorem potY (f y z : ℝ) :
    ∃ a, ∀ c : ℝ, potential f y z + a*(c-f) ≤ potential c (y+25*(c-f)) z := by
  obtain ⟨u,hu⟩ := alongY (25*f-11-y-z) y z
  refine ⟨2213*25*u - 20*(11250*(1-2*f)+25*(4*y+144)), fun c => ?_⟩
  specialize hu (25*(c-f))
  unfold potential N
  rw [show 25*c-11-(y+25*(c-f))-z = 25*f-11-y-z from by ring]
  linarith only [hu, sq_nonneg (c-f)]

private theorem potZ (f y z : ℝ) :
    ∃ a, ∀ c : ℝ, potential f y z + a*(c-f) ≤ potential c y (z+25*(c-f)) := by
  obtain ⟨u,hu⟩ := alongZ (25*f-11-y-z) y z
  refine ⟨2213*25*u - 20*(11250*(1-2*f)+25*(36*z+96)), fun c => ?_⟩
  specialize hu (25*(c-f))
  unfold potential N
  rw [show 25*c-11-y-(z+25*(c-f)) = 25*f-11-y-z from by ring]
  linarith only [hu]

private def mix (p r x y z : ℝ) := (1-p-r)*x + p*y + r*z

private theorem mix_le {p r x y z x' y' z' : ℝ}
    (hp : 0 ≤ p) (hr : 0 ≤ r) (hs : p+r ≤ 1)
    (hx : x ≤ x') (hy : y ≤ y') (hz : z ≤ z') :
    mix p r x y z ≤ mix p r x' y' z' :=
  add_le_add (add_le_add (mul_le_mul_of_nonneg_left hx (by linarith : 0 ≤ 1-p-r))
    (mul_le_mul_of_nonneg_left hy hp)) (mul_le_mul_of_nonneg_left hz hr)

private theorem pot_mix (f y z p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) (hs : p+r ≤ 1) :
    ∃ a, ∀ c : ℝ, potential f y z + a*(c-f) ≤
      mix p r (potential c y z) (potential c (y+25*(c-f)) z)
        (potential c y (z+25*(c-f))) := by
  obtain ⟨x, hx⟩ := potX f y z
  obtain ⟨y', hy⟩ := potY f y z
  obtain ⟨z', hz⟩ := potZ f y z
  refine ⟨mix p r x y' z', fun c => ?_⟩
  apply le_trans _ (mix_le hp hr hs (hx c) (hy c) (hz c))
  unfold mix
  exact le_of_eq (by ring)

private def slope (f p r y z : ℝ) :=
  p*(50*(y-3*z+3)+50*f*(6*z-9)) + r*(-150*(y-3*z+3)+150*f*(2*y-3))

private def branch (f p r c u v w y z : ℝ) :=
  score c (u+(c-f)^2*p) (v+(c-f)^2*r)
    (w+u*((c-f)*r)+v*((c-f)*p)+c*((c-f)*p)*((c-f)*r)) y z

private theorem score_mix (f p r c u v w y z : ℝ) (hc : 0 ≤ c) (hp : 0 ≤ p) (hr : 0 ≤ r) :
    mix p r (24486845 * score c u v w y z)
      (24486845 * score c u v w (y+25*(c-f)) z)
      (24486845 * score c u v w y (z+25*(c-f))) ≤
      24486845 * (branch f p r c u v w y z + slope f p r y z*(c-f)) := by
  unfold mix branch score slope
  linarith only [mul_nonneg (mul_nonneg hc (sq_nonneg (c-f))) (mul_nonneg hp hr)]

private theorem child (f p r y z : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) (hs : p+r ≤ 1) :
    ∃ a, ∀ c u v w : ℝ, 0 ≤ c →
      (∀ Y Z, potential c Y Z ≤ 24486845 * score c u v w Y Z) →
      potential f y z + a*(c-f) ≤ 24486845 * branch f p r c u v w y z := by
  obtain ⟨a, ha⟩ := pot_mix f y z p r hp hr hs
  refine ⟨a - 24486845*slope f p r y z, ?_⟩
  intro c u v w hc ih
  have hm := (ha c).trans (mix_le hp hr hs (ih _ _) (ih _ _) (ih _ _))
  linarith only [hm.trans (score_mix f p r c u v w y z hc hp hr)]

private theorem merge {θ f a m c u v w c' u' v' w' y z : ℝ}
    (hθ : 0 < θ) (hθ' : θ < 1) (hf : f = θ*c + (1-θ)*c')
    (hl : m + a*(c-f) ≤ 24486845 * score c u v w y z)
    (hr : m + a*(c'-f) ≤ 24486845 * score c' u' v' w' y z) :
    m ≤ 24486845 * score f (θ*u+(1-θ)*u') (θ*v+(1-θ)*v') (θ*w+(1-θ)*w') y z := by
  subst f
  unfold score at *
  linarith only [mul_le_mul_of_nonneg_left hl hθ.le,
    mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hθ'.le)]

open Milton.Transport
variable {d : ℕ}

theorem potential_le {t : Tree d} (ht : t.Valid) {p r : Tree.Symbol d}
    (hs : ∀ n, (∑ i, n i ^ 2) = 1 → 0 ≤ p n ∧ 0 ≤ r n ∧ p n + r n ≤ 1) :
    ∀ y z, potential t.frac y z ≤ 24486845 * score t.frac (t.mu p) (t.mu r) (t.K p r) y z := by
  induction t with
  | leaf b =>
    intro y z
    cases b
    · simpa [Tree.frac, Tree.mu, Tree.K, Tree.avg, Tree.tr] using terminal_zero y z
    · simpa [Tree.frac, Tree.mu, Tree.K, Tree.avg, Tree.tr] using terminal_one y z
  | node n θ l r' il ir =>
    intro y z
    rcases ht with ⟨hn,hθ,hθ',hl,hr⟩
    obtain ⟨hp,hq,hpq⟩ := hs n hn
    obtain ⟨a, ha⟩ := child (Transport.Tree.node n θ l r').frac (p n) (r n) y z hp hq hpq
    have h₁ := ha _ _ _ _ (Tree.frac_mem hl).1 (il hl)
    have h₂ := ha _ _ _ _ (Tree.frac_mem hr).1 (ir hr)
    unfold branch at h₁ h₂
    rw [Tree.mu_node, Tree.mu_node, Tree.K_node]
    exact merge (f := (Transport.Tree.node n θ l r').frac) (c := l.frac) (c' := r'.frac) hθ hθ' rfl h₁ h₂

end Milton.Fork

namespace Milton.Transport.Tree

open Milton.Fork

/-- The uniform four-rectangle obstruction. The depth and directions are
unrestricted. At each normal both directional shares may be fractional. -/
theorem fork_stronger {d : ℕ} {t : Tree d} (h : t.Valid) {p r : Symbol d}
    (hs : ∀ n, (∑ i, n i ^ 2) = 1 → 0 ≤ p n ∧ 0 ≤ r n ∧ p n + r n ≤ 1) :
    10/2213 ≤ 9 + 27*t.frac + 175*t.mu p + 5175*t.mu r + 7500*t.K p r := by
  have hh := potential_le h hs 0 0
  unfold potential N score at hh
  linarith only [hh, root (25*t.frac-11-0-0), sq_nonneg (t.frac - 1/2)]

theorem fork {d : ℕ} {t : Tree d} (h : t.Valid) {p r : Symbol d}
    (hs : ∀ n, (∑ i, n i ^ 2) = 1 → 0 ≤ p n ∧ 0 ≤ r n ∧ p n + r n ≤ 1) :
    1/225 ≤ 9 + 27*t.frac + 175*t.mu p + 5175*t.mu r + 7500*t.K p r :=
  (by norm_num : (1:ℝ)/225 ≤ 10/2213).trans (fork_stronger h hs)

end Milton.Transport.Tree
