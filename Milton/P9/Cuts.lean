import Milton.P9.Sweep

/-! A protected column is split into three rigid parts separated by
the interiors of its two bars. The full support fits in the resulting
union and the end plateaus fit in their respective rigid parts. -/

noncomputable section
namespace Milton.P9
open Milton.Elastic Set
variable {d : ℕ}

def shell (i : Fin d) (o : X d) (w B : ℝ) := slab i o w B (-6) 6

def foot (i : Fin d) (o : X d) (w B r : ℝ) : Set (X d) :=
  shell i o w B ∩ {x | x i - o i ≤ -(w/2) - (3/4)*r}

def waist (i : Fin d) (o : X d) (w B r : ℝ) : Set (X d) :=
  shell i o w B ∩ {x | |x i - o i| ≤ w/2 - (3/4)*r}

def head (i : Fin d) (o : X d) (w B r : ℝ) : Set (X d) :=
  shell i o w B ∩ {x | w/2 + (3/4)*r ≤ x i - o i}

structure Cuts (i : Fin d) (o : X d) (w B r : ℝ) (q q' : Bar d) : Prop where
  foot_compact : IsCompact (foot i o w B r)
  waist_compact : IsCompact (waist i o w B r)
  head_compact : IsCompact (head i o w B r)
  apart : Disjoint q.region q'.region
  low : ∀ x ∈ q.region, x ∈ shell i o w B ∧ x i - o i ∈ Ioo (-(3/4)*w) (-(1/4)*w)
  high : ∀ x ∈ q'.region, x ∈ shell i o w B ∧ x i - o i ∈ Ioo ((1/4)*w) ((3/4)*w)
  left : ∀ z ∈ barBox d, z i ≤ -3/4 → q.point z ∈ foot i o w B r
  first : ∀ z ∈ barBox d, 3/4 ≤ z i → q.point z ∈ waist i o w B r
  last : ∀ z ∈ barBox d, z i ≤ -3/4 → q'.point z ∈ waist i o w B r
  right : ∀ z ∈ barBox d, 3/4 ≤ z i → q'.point z ∈ head i o w B r

def CutSupport (i : Fin d) (o : X d) (w B r : ℝ) (q q' : Bar d) (σ : Field d) : Prop :=
  ∀ x, σ x ≠ 0 → x ∈ foot i o w B r ∨ x ∈ waist i o w B r ∨ x ∈ head i o w B r ∨
    x ∈ q.region ∨ x ∈ q'.region

end Milton.P9
