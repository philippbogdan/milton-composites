import Milton.P8.Slab
import Milton.P8.Gluing
import Milton.P8.PackGroups

/-!
Two finite patch families in disjoint open slabs. Each family may be
empty. The share covered on each side differs from its prescribed share
by at most the common error.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set

variable {d : ℕ} {L : Lattice d} {i : Fin d} {t ε : ℝ}

attribute [local instance] period_probability

structure SlabPack (L : Lattice d) (i : Fin d) (t ε : ℝ) where
  n : ℕ
  m : ℕ
  left : Fin n → Patch L
  right : Fin m → Patch L
  inl : ∀ j, (left j).region ⊆ slabRegion L i 0 t
  inr : ∀ j, (right j).region ⊆ slabRegion L i t 1
  apart : Pairwise (fun j k =>
    Disjoint ((Sum.elim left right) j).region ((Sum.elim left right) k).region)
  covl : |(∑ j, (left j).share) - t| ≤ ε
  covr : |(∑ j, (right j).share) - (1-t)| ≤ ε

private theorem single_slab_pack (hd : 2 ≤ d) (L : Lattice d) (i : Fin d)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hε : 0 < ε) :
    ∃ (n : ℕ) (q : Fin n → Patch L), (∀ j, (q j).region ⊆ slabRegion L i a b) ∧
      Pairwise (fun j k => Disjoint (q j).region (q k).region) ∧
      |(∑ j, (q j).share) - (b-a)| ≤ ε := by
  obtain ⟨m,q,hq,hdis,hcov⟩ := pack_open_pos (by omega : 0 < d) L (slabRegion L i a b)
    (slabRegion_open _ _ _ _) (fun _ h => ((slabRegion_mem ha hb).mp h).1) hε
  have hub : (∑ j, (q j).share) ≤ (periodMeasure L).real (slabRegion L i a b) := by
    rw [← share_sum q hdis]
    exact measureReal_mono (iUnion_subset hq)
  rw [slabRegion_mass L i ha hab hb] at hub hcov
  exact ⟨m,q,hq,hdis,abs_le.mpr ⟨by linarith,by linarith⟩⟩

theorem pack_slabs (hd : 2 ≤ d) (L : Lattice d) (i : Fin d)
    (ht : 0 ≤ t) (ht1 : t ≤ 1) (hε : 0 < ε) : Nonempty (SlabPack L i t ε) := by
  obtain ⟨n,q,hq,hdq,hc⟩ := single_slab_pack hd L i le_rfl ht ht1 hε
  obtain ⟨m,r,hr,hdr,hc'⟩ := single_slab_pack hd L i ht ht1 le_rfl hε
  rw [sub_zero] at hc
  refine ⟨n,m,q,r,hq,hr,?_,hc,hc'⟩
  have hcross (j k) : Disjoint (q j).region (r k).region := by
    apply disjoint_left.mpr
    intro x hx hx'
    have hl := ((slabRegion_mem le_rfl ht1).mp (hq j hx)).2.2
    have hr' := ((slabRegion_mem ht le_rfl).mp (hr k hx')).2.1
    exact hl.not_ge hr'.le
  rintro (j|j) (k|k) hjk
  · exact hdq (fun h => hjk (congrArg Sum.inl h))
  · exact hcross _ _
  · exact (hcross _ _).symm
  · exact hdr (fun h => hjk (congrArg Sum.inr h))

namespace SlabPack
variable (s : SlabPack L i t ε)

abbrev Index (s : SlabPack L i t ε) := Fin s.n ⊕ Fin s.m

def patches : s.Index → Patch L := Sum.elim s.left s.right

def copies {E : Type} (x y : E) : s.Index → E :=
  Sum.elim (fun _ => x) (fun _ => y)

def a : ℝ := ∑ j, (s.left j).share

def b : ℝ := ∑ j, (s.right j).share

theorem a_nonneg : 0 ≤ s.a := Finset.sum_nonneg fun _ _ => measureReal_nonneg

theorem b_nonneg : 0 ≤ s.b := Finset.sum_nonneg fun _ _ => measureReal_nonneg

theorem total (w : s.Index → ℝ) {x y : ℝ}
    (hl : ∀ j, w (.inl j) = x) (hr : ∀ j, w (.inr j) = y) :
    (∑ k, (s.patches k).share * w k) = s.a * x + s.b * y := by
  rw [Fintype.sum_sum_type, a, b, Finset.sum_mul, Finset.sum_mul]
  simp only [patches, Sum.elim_inl, Sum.elim_inr, hl, hr]

variable {U V : Set (X d)} {c : Cell d}

theorem fill (hu : U ⊆ openCube d) (hv : V ⊆ openCube d)
    (hmu : NullMeasurableSet U volume) (hmv : NullMeasurableSet V volume) :
    ∃ c, Filling (fullCell L) s.patches (s.copies U V) c := by
  apply fill_cells _ _ s.apart (fun _ => subset_univ _)
  · rintro (k|k)
    · exact hu
    · exact hv
  · rintro (k|k)
    · exact hmu
    · exact hmv

theorem fraction (h : Filling (fullCell L) s.patches (s.copies U V) c) :
    c.frac = 1 - (s.a * (1-cubeFrac U) + s.b * (1-cubeFrac V)) := by
  rw [h.frac, fullCell_frac]
  exact congrArg (1 - ·) (s.total (fun k => 1 - cubeFrac (s.copies U V k))
    (fun _ => rfl) (fun _ => rfl))

theorem regular (h : Filling (fullCell L) s.patches (s.copies U V) c)
    (hu : volume (frontier U) = 0) (hv : volume (frontier V) = 0) :
    c.avg (frontier c.solid) = 0 := by
  apply h.regular (by simp [fullCell])
  rintro (k|k)
  · exact hu
  · exact hv

end SlabPack
end Milton.P8
