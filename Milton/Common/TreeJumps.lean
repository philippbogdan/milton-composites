import Milton.Defs.Transport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Order.Interval.Set.Defs

/-!
A directional multiplier on a laminate sums changes of conditional phase
fraction down a branch, multiplying each change by the symbol at the
normal of that fork. All averages below include the volume weights.
-/

noncomputable section
namespace Milton.Transport.Tree

variable {d : ℕ}

abbrev Symbol (d : ℕ) := (Fin d → ℝ) → ℝ

def chi (t : Tree d) (i : t.Leaf) : ℝ := if t.label i then 1 else 0

def tr : (t : Tree d) → Symbol d → t.Leaf → ℝ
  | leaf _, _, _ => 0
  | node n θ l r, p, i =>
    Sum.elim
      (fun j => l.tr p j + (l.frac - (node n θ l r).frac) * p n)
      (fun j => r.tr p j + (r.frac - (node n θ l r).frac) * p n) i

def mu (t : Tree d) (p : Symbol d) : ℝ :=
  t.avg (fun i => t.chi i * t.tr p i)

def K (t : Tree d) (p r : Symbol d) : ℝ :=
  t.avg (fun i => t.chi i * t.tr p i * t.tr r i)

theorem avg_add (t : Tree d) (a b : t.Leaf → ℝ) :
    t.avg (fun i => a i + b i) = t.avg a + t.avg b := by
  induction t with
  | leaf => rfl
  | node n θ l r il ir =>
    simp only [avg, il, ir]
    ring

theorem avg_sub (t : Tree d) (a b : t.Leaf → ℝ) :
    t.avg (fun i => a i - b i) = t.avg a - t.avg b := by
  induction t with
  | leaf => rfl
  | node n θ l r il ir =>
    simp only [avg, il, ir]
    ring

theorem avg_smul (t : Tree d) (c : ℝ) (a : t.Leaf → ℝ) :
    t.avg (fun i => c * a i) = c * t.avg a := by
  induction t with
  | leaf => rfl
  | node n θ l r il ir =>
    simp only [avg, il, ir]
    ring

theorem avg_mul (t : Tree d) (a : t.Leaf → ℝ) (c : ℝ) :
    t.avg (fun i => a i * c) = t.avg a * c := by
  simpa only [mul_comm c] using t.avg_smul c a

theorem avg_const (t : Tree d) (c : ℝ) :
    t.avg (fun _ => c) = c := by
  induction t with
  | leaf => rfl
  | node n θ l r il ir =>
    simp only [avg, il, ir]
    ring

theorem avg_mono {t : Tree d} (h : t.Valid) {a b : t.Leaf → ℝ}
    (hab : ∀ i, a i ≤ b i) : t.avg a ≤ t.avg b := by
  induction t with
  | leaf => exact hab ()
  | node n θ l r il ir =>
    rcases h with ⟨_, hθ, hθ', hl, hr⟩
    exact add_le_add (mul_le_mul_of_nonneg_left (il hl (fun i => hab (.inl i))) hθ.le)
      (mul_le_mul_of_nonneg_left (ir hr (fun i => hab (.inr i))) (sub_nonneg.mpr hθ'.le))

theorem avg_nonneg {t : Tree d} (h : t.Valid) {a : t.Leaf → ℝ}
    (ha : ∀ i, 0 ≤ a i) : 0 ≤ t.avg a := by
  simpa only [avg_const] using avg_mono h (a := fun _ => 0) ha

theorem avg_chi (t : Tree d) : t.avg t.chi = t.frac := by
  induction t with
  | leaf => rfl
  | node n θ l r il ir =>
    change θ * l.avg l.chi + (1 - θ) * r.avg r.chi = _
    rw [il, ir, frac]

theorem frac_mem {t : Tree d} (h : t.Valid) : t.frac ∈ Set.Icc (0 : ℝ) 1 := by
  rw [← t.avg_chi]
  constructor
  · exact avg_nonneg h (by intro i; unfold chi; split <;> simp)
  · simpa only [avg_const] using avg_mono h (a := t.chi) (b := fun _ => 1)
      (by intro i; unfold chi; split <;> simp)

theorem avg_tr (t : Tree d) (p : Symbol d) : t.avg (t.tr p) = 0 := by
  induction t with
  | leaf => rfl
  | node n θ l r il ir =>
    simp only [avg, tr, Sum.elim_inl, Sum.elim_inr, avg_add, avg_const, il, ir, frac]
    ring

theorem tr_add (t : Tree d) (p q : Symbol d) :
    t.tr (fun n => p n + q n) = fun i => t.tr p i + t.tr q i := by
  induction t with
  | leaf => funext i; simp [tr]
  | node n θ l r il ir =>
    funext i
    cases i <;> simp only [tr, Sum.elim_inl, Sum.elim_inr, il, ir] <;> ring

theorem tr_smul (t : Tree d) (c : ℝ) (p : Symbol d) :
    t.tr (fun n => c * p n) = fun i => c * t.tr p i := by
  induction t with
  | leaf => funext i; simp [tr]
  | node n θ l r il ir =>
    funext i
    cases i <;> simp only [tr, Sum.elim_inl, Sum.elim_inr, il, ir] <;> ring

theorem chi_inl (n : Fin d → ℝ) (θ : ℝ) (l r : Tree d) (i : l.Leaf) :
    (node n θ l r).chi (.inl i) = l.chi i := rfl

theorem chi_inr (n : Fin d → ℝ) (θ : ℝ) (l r : Tree d) (i : r.Leaf) :
    (node n θ l r).chi (.inr i) = r.chi i := rfl

theorem mu_node (n : Fin d → ℝ) (θ : ℝ) (l r : Tree d) (p : Symbol d) :
    (node n θ l r).mu p =
      θ * (l.mu p + (l.frac - (node n θ l r).frac)^2 * p n) +
      (1 - θ) * (r.mu p + (r.frac - (node n θ l r).frac)^2 * p n) := by
  simp only [mu, avg, chi_inl, chi_inr, tr, Sum.elim_inl, Sum.elim_inr,
    mul_add, avg_add, avg_mul, avg_chi, frac]
  ring

theorem mu_const (t : Tree d) (c : ℝ) :
    t.mu (fun _ => c) = t.frac * (1 - t.frac) * c := by
  induction t with
  | leaf b => cases b <;> simp [mu, avg, tr, frac]
  | node n θ l r il ir =>
    rw [mu_node, il, ir, frac]
    ring

theorem mu_mono {t : Tree d} (h : t.Valid) {p r : Symbol d}
    (hp : ∀ n, (∑ i, n i ^ 2) = 1 → p n ≤ r n) : t.mu p ≤ t.mu r := by
  induction t with
  | leaf => simp [mu, avg, tr]
  | node n θ l t' il ir =>
    rcases h with ⟨hn, hθ, hθ', hl, hr⟩
    rw [mu_node, mu_node]
    exact add_le_add
      (mul_le_mul_of_nonneg_left
        (add_le_add (il hl) (mul_le_mul_of_nonneg_left (hp n hn) (sq_nonneg _))) hθ.le)
      (mul_le_mul_of_nonneg_left
        (add_le_add (ir hr) (mul_le_mul_of_nonneg_left (hp n hn) (sq_nonneg _)))
          (sub_nonneg.mpr hθ'.le))

theorem mu_nonneg {t : Tree d} (h : t.Valid) {p : Symbol d}
    (hp : ∀ n, (∑ i, n i ^ 2) = 1 → 0 ≤ p n) : 0 ≤ t.mu p := by
  simpa only [mu_const, mul_zero] using mu_mono h (p := fun _ => 0) hp

theorem mu_add (t : Tree d) (p r : Symbol d) :
    t.mu (fun n => p n + r n) = t.mu p + t.mu r := by
  simp only [mu, tr_add, mul_add, avg_add]

theorem mu_smul (t : Tree d) (c : ℝ) (p : Symbol d) :
    t.mu (fun n => c * p n) = c * t.mu p := by
  simp only [mu, tr_smul, mul_left_comm _ c, avg_smul]

theorem avg_tr_mul_tr (t : Tree d) (p q : Symbol d) :
    t.avg (fun i => t.tr p i * t.tr q i) = t.mu (fun n => p n * q n) := by
  induction t with
  | leaf => simp [avg, mu, tr]
  | node n θ l r il ir =>
    rw [mu_node]
    simp only [avg, tr, Sum.elim_inl, Sum.elim_inr, mul_add, add_mul, avg_add,
      avg_mul, avg_smul, avg_tr, avg_const, il, ir]
    ring

theorem K_comm (t : Tree d) (p q : Symbol d) : t.K p q = t.K q p := by
  unfold K
  congr 1
  funext i
  ring

theorem K_add (t : Tree d) (p q r : Symbol d) :
    t.K (fun n => p n + q n) r = t.K p r + t.K q r := by
  simp only [K, tr_add, mul_add, add_mul, avg_add]

theorem K_smul (t : Tree d) (c : ℝ) (p q : Symbol d) :
    t.K (fun n => c * p n) q = c * t.K p q := by
  simp only [K, tr_smul, mul_left_comm _ c, mul_assoc c, avg_smul]

theorem K_shift (t : Tree d) (p q : Symbol d) (a b : ℝ) :
    t.avg (fun i => t.chi i * (t.tr p i + a) * (t.tr q i + b)) =
      t.K p q + t.mu p * b + t.mu q * a + t.frac * a * b := by
  have e : (fun i => t.chi i * (t.tr p i + a) * (t.tr q i + b)) =
      fun i => t.chi i * t.tr p i * t.tr q i + t.chi i * t.tr p i * b +
               t.chi i * t.tr q i * a + t.chi i * a * b := by
    funext i
    ring
  rw [e]
  simp only [avg_add, avg_mul, avg_chi, K, mu]

theorem K_node (n : Fin d → ℝ) (θ : ℝ) (l r : Tree d) (p q : Symbol d) :
    (node n θ l r).K p q =
      θ * (l.K p q + l.mu p * ((l.frac - (node n θ l r).frac) * q n)
        + l.mu q * ((l.frac - (node n θ l r).frac) * p n)
        + l.frac * ((l.frac - (node n θ l r).frac) * p n)
          * ((l.frac - (node n θ l r).frac) * q n)) +
      (1 - θ) * (r.K p q + r.mu p * ((r.frac - (node n θ l r).frac) * q n)
        + r.mu q * ((r.frac - (node n θ l r).frac) * p n)
        + r.frac * ((r.frac - (node n θ l r).frac) * p n)
          * ((r.frac - (node n θ l r).frac) * q n)) := by
  rw [K, avg]
  simp only [chi_inl, chi_inr, tr, Sum.elim_inl, Sum.elim_inr, K_shift]

end Milton.Transport.Tree
