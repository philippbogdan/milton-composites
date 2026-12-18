import Milton.P9.Block
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith

/-!
Geometry shared by the ideal and actual face pressures. A signed
pressure has mass and first moment prescribed on the virtual face
even though its support stays strictly inside the block.
-/
noncomputable section
namespace Milton.P9.Central
open Milton.Elastic MeasureTheory Set
open scoped ContDiff

variable {d M : ℕ} {w B : ℝ} {i : Fin d} {k : FaceTile M i} {x : X d}

structure Size (M : ℕ) (w : ℝ) : Prop where
  large : 4 ≤ (M : ℝ)
  pos : 0 < w
  small : w < 1/64

theorem Size.Mpos (h : Size M w) : 0 < M := by
  have h' := h.large
  exact_mod_cast (show 0 < (M : ℝ) by linarith)

theorem index_le (k : Fin M) : (k.val : ℝ) + 1 ≤ M := by
  exact_mod_cast (show k.val + 1 ≤ M from k.isLt)

theorem index_nonneg (k : Fin M) : (0 : ℝ) ≤ k.val := by positivity

theorem compact_bulk (d M : ℕ) (w : ℝ) : IsCompact (bulk d M w) := by
  have he : bulk d M w = Icc (fun _ : Fin d => 3*w/4) (fun _ => (M:ℝ) - 3*w/4) := by
    ext x
    exact ⟨fun h => ⟨fun j => (h j).1,fun j => (h j).2⟩,fun h j => ⟨h.1 j,h.2 j⟩⟩
  rw [he]
  exact isCompact_Icc

/-- The high face is at M, the other face at zero. -/
def plane (M : ℕ) (s : Bool) : ℝ := if s then (M:ℝ) else 0

def depth (M : ℕ) (s : Bool) (t : ℝ) : ℝ := if s then (M:ℝ) - t else t

theorem depth_continuous (M : ℕ) (s : Bool) : Continuous (depth M s) := by
  cases s
  · exact continuous_id
  · exact continuous_const.sub continuous_id

theorem depth_range (h : Size M w) {r : ℝ} {s : Bool}
    (hr : depth M s r ∈ Icc w (6*w)) : r ∈ Icc w ((M:ℝ)-w) := by
  cases s <;> simp only [depth,Bool.false_eq_true,ite_false,ite_true,mem_Icc] at hr ⊢ <;>
    constructor <;> linarith [h.large,h.small]

def spot (w : ℝ) (s : Bool) (i : Fin d) (k : FaceTile M i) : Set (X d) :=
  {x | (∀ j, x j ∈ Icc w ((M:ℝ)-w)) ∧ depth M s (x i) ∈ Icc w (6*w) ∧
    ∀ j : {j : Fin d // j ≠ i},
      x j ∈ Icc ((k j).val:ℝ) (((k j).val:ℝ)+1+2*w)}

theorem spot_closed (w : ℝ) (s : Bool) (i : Fin d) (k : FaceTile M i) :
    IsClosed (spot w s i k) := by
  change IsClosed ({x : X d | ∀ j, x j ∈ Icc w ((M:ℝ)-w)} ∩
    ((fun x => depth M s (x i)) ⁻¹' Icc w (6*w) ∩
    {x : X d | ∀ j : {j : Fin d // j ≠ i},
      x j ∈ Icc ((k j).val:ℝ) (((k j).val:ℝ)+1+2*w)}))
  simp only [ofPred_forall]
  exact (isClosed_iInter fun j => isClosed_Icc.preimage (continuous_apply j)).inter
    ((isClosed_Icc.preimage ((depth_continuous M s).comp (continuous_apply i))).inter
    (isClosed_iInter fun j => isClosed_Icc.preimage (continuous_apply j.val)))

theorem spot_bulk (h : Size M w) {s : Bool} : spot w s i k ⊆ bulk d M w := by
  intro x hx j
  constructor <;> linarith [(hx.1 j).1,(hx.1 j).2,h.pos]

theorem in_spot (h : Size M w) {s : Bool} (ha : depth M s (x i) ∈ Icc w (6*w))
    (ht : ∀ j ≠ i, |x j - tileCenter i k 0 j| ≤ 1/4) : x ∈ spot w s i k := by
  have hl (j : {j : Fin d // j ≠ i}) :
      x j ∈ Icc ((k j).val:ℝ) (((k j).val:ℝ)+1+2*w) ∧
      x j ∈ Icc w ((M:ℝ)-w) := by
    have hj := abs_le.mp (ht j j.property)
    simp only [tileCenter,dite_eq_right j.property] at hj
    constructor <;> constructor <;>
      linarith [hj.1,hj.2,h.pos,h.small,index_nonneg (k j),index_le (k j)]
  refine ⟨?_,ha,fun j => (hl j).1⟩
  intro j
  by_cases he : j = i
  · subst j; exact depth_range h ha
  · exact (hl ⟨j,he⟩).2

/-- Either a product taper or the final prescribed face profile. -/
structure Pressure (w B : ℝ) (s : Bool) (i : Fin d) (k : FaceTile M i)
    (f : X d → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  inside : tsupport f ⊆ spot w s i k
  bound : ∀ x, |f x| ≤ B
  mass : (∫ x, f x) = 1
  first : ∀ j, (∫ x, x j * f x) = tileCenter i k (plane M s) j

variable {P : X d → ℝ} {s : Bool}

theorem Pressure.compact (h : Size M w) (hp : Pressure w B s i k P) : HasCompactSupport P :=
  (compact_bulk d M w).of_isClosed_subset (isClosed_tsupport _) (hp.inside.trans (spot_bulk h))

theorem pressure_high (h : Size M w)
    (hp : TileLoad i k ((M:ℝ)-6*w) ((M:ℝ)-3*w) M B P) :
    Pressure w B true i k P := by
  refine ⟨hp.smooth,?_,hp.bound,hp.mass,hp.first⟩
  intro x hx
  obtain ⟨⟨ha,hb⟩,ht⟩ := hp.inside hx
  exact in_spot h (by simp only [depth,ite_true,mem_Icc]; constructor <;> linarith [h.pos]) ht

theorem pressure_low (h : Size M w) (hp : TileLoad i k (3*w) (6*w) 0 B P) :
    Pressure w B false i k P := by
  refine ⟨hp.smooth,?_,hp.bound,hp.mass,hp.first⟩
  intro x hx
  obtain ⟨⟨ha,hb⟩,ht⟩ := hp.inside hx
  exact in_spot h ⟨by change w ≤ x i; linarith [h.pos],hb⟩ ht

end Milton.P9.Central
