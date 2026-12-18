import Milton.P9.CorridorLinks

/-!
Open margins for all primary and secondary collar cuts. Once the
compact routes have these margins, one simultaneous thickening keeps
every required disjointness and every end constraint.
-/

noncomputable section
namespace Milton.P9.Collar
open Milton.Elastic Set
open scoped Classical

variable {d M : ℕ} {κ γ τ : Type} {U : Set (X d)}
variable {t s : Fin d → Fin d} {u : γ → ℝ} {w ρ B v : ℝ}
variable {A : Lane d M γ → κ} {i : τ → Fin d} {o : τ → X d}
variable {a b : τ → κ} {x : X d} {L : κ → Set (X d)}

def handle (i : τ → Fin d) (o : τ → X d) (v B : ℝ) (j : τ) :=
  slab (i j) (o j) v B (-6) 6

def allowed (t : Fin d → Fin d) (u : γ → ℝ) (w ρ B : ℝ) (A : Lane d M γ → κ)
    (i : τ → Fin d) (o : τ → X d) (v : ℝ) (a b : τ → κ) (k : κ) : Set (X d) :=
  {x | x ∈ gap d M w ∧
    (∀ j, x ∉ caseBox t u w ρ j ∨
      A j = k ∧ |x j.1 - anchor t u j j.1| < w/4) ∧
    ∀ j, x ∉ handle i o v B j ∨
      (a j = k ∧ x (i j) - o j (i j) < -(3/4)*v) ∨
      (b j = k ∧ (3/4)*v < x (i j) - o j (i j))}

theorem open_allowed [Fintype γ] [Fintype τ] (k : κ) :
    IsOpen (allowed t u w ρ B A i o v a b k) := by
  simp only [allowed,ofPred_and,ofPred_forall,ofPred_or]
  refine gap_open.inter (IsOpen.inter ?_ ?_)
  · apply isOpen_iInter_of_finite
    intro j
    refine (closed_case _ _ _ _).isOpen_compl.union ?_
    exact isOpen_const.inter (isOpen_lt (by fun_prop) continuous_const)
  · apply isOpen_iInter_of_finite
    intro j
    refine (slab_closed _ _ _ _ _ _).isOpen_compl.union ?_
    exact (isOpen_const.inter (isOpen_lt (by fun_prop) continuous_const)).union
      (isOpen_const.inter (isOpen_lt continuous_const (by fun_prop)))

theorem Columns.join_primary (c : Columns t s u w ρ B M U)
    (hU : ∀ k, L k ⊆ U) (k : κ) (hx : x ∈ joined t s u w ρ B A L k)
    (j : Lane d M γ) (hj : x ∈ caseBox t u w ρ j) :
    A j = k ∧ |x j.1 - anchor t u j j.1| < w/4 := by
  rcases hx with hx|hx
  · exact (disjoint_left.mp (c.room.free j) (hU k hx) hj).elim
  obtain ⟨l,hl⟩ := mem_iUnion.mp hx
  have h := c.bounds _ hl
  have he : j = l.val := Classical.byContradiction fun hne => disjoint_left.mp (c.room.separate hne)
    (c.double j hj) h.1
  subst j
  exact ⟨l.property,h.2.trans_lt (by linarith [c.positive])⟩

theorem Columns.join_secondary (c : Columns t s u w ρ B M U) (hv : 0 < v)
    (hs : ∀ j, handle i o v B j ⊆ U)
    (hg : ∀ j k, Disjoint (handle i o v B j) (guards t s u ρ A k))
    (ht : ∀ j k, ∀ x ∈ L k, x ∈ handle i o v B j →
      (a j = k ∧ x (i j) - o j (i j) ≤ -v) ∨
      (b j = k ∧ v ≤ x (i j) - o j (i j)))
    (k : κ) (hx : x ∈ joined t s u w ρ B A L k) (j : τ)
    (hj : x ∈ handle i o v B j) :
    (a j = k ∧ x (i j) - o j (i j) < -(3/4)*v) ∨
    (b j = k ∧ (3/4)*v < x (i j) - o j (i j)) := by
  rcases hx with hx|hx
  · rcases ht j k x hx hj with ⟨he,h⟩|⟨he,h⟩
    · exact Or.inl ⟨he,by linarith⟩
    · exact Or.inr ⟨he,by linarith⟩
  obtain ⟨l,hl⟩ := mem_iUnion.mp hx
  rcases hl with hl|hl
  · exact (disjoint_left.mp (hg j k) hj (mem_iUnion.mpr ⟨l,hl⟩)).elim
  · exact (disjoint_left.mp (c.room.free l.val) (hs j hj) (c.middle_small _ hl).1).elim

theorem Columns.lift [Fintype γ] [Fintype κ] [Fintype τ]
    (c : Columns t s u w ρ B M U) (hv : 0 < v)
    (hs : ∀ j, handle i o v B j ⊆ U)
    (hg : ∀ j k, Disjoint (handle i o v B j) (guards t s u ρ A k))
    (hL : ∀ k, IsCompact (L k) ∧ IsConnected (L k) ∧ starts t s u ρ A k ⊆ L k ∧ L k ⊆ U)
    (hd : Pairwise fun k l => Disjoint (L k) (L l))
    (hS : ∀ k l, k ≠ l → Disjoint (L k) (guards t s u ρ A l))
    (ht : ∀ j k, ∀ x ∈ L k, x ∈ handle i o v B j →
      (a j = k ∧ x (i j) - o j (i j) ≤ -v) ∨
      (b j = k ∧ v ≤ x (i j) - o j (i j))) :
    let K := joined t s u w ρ B A L
    ∃ V : κ → Set (X d), (∀ k, K k ⊆ V k ∧ IsOpen (V k) ∧
      IsConnected (V k) ∧ IsCompact (closure (V k)) ∧
      closure (V k) ⊆ allowed t u w ρ B A i o v a b k) ∧
      Pairwise fun k l => Disjoint (closure (V k)) (closure (V l)) := by
  have hU (k) := (hL k).2.2.2
  have he (k) := c.join_good k (hL k)
  apply thicken (fun k => (he k).1) (fun k => (he k).2.1) (c.join_disjoint hU hd hS)
    open_allowed _ (B := gapBox d M w) isCompact_Icc (fun _ _ hx => gap_subset hx.1)
  intro k x hx
  exact ⟨(he k).2.2 hx,fun j => or_iff_not_imp_left.mpr fun hj =>
    c.join_primary hU k hx j (not_not.mp hj),
    fun j => or_iff_not_imp_left.mpr fun hj =>
      c.join_secondary hv hs hg ht k hx j (not_not.mp hj)⟩

end Milton.P9.Collar
