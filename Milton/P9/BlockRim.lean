import Milton.P9.BlockGeometry

/-!
All high-face pressure supports lie in a single fixed compact subset
of a connected open rim. The point near the high corner belongs to
every slab. This allows one small residual correction on the rim.
-/
noncomputable section
namespace Milton.P9.Central
open Milton.Elastic Set

variable {d M : ℕ} {w : ℝ} {i : Fin d} {k : FaceTile M i} {x : X d}

def rim (d M : ℕ) (w : ℝ) : Set (X d) :=
  {x | (∀ j, x j ∈ Ioo (3*w/4) ((M:ℝ)-3*w/4)) ∧ ∃ i, (M:ℝ)-7*w < x i}

def pad (d M : ℕ) (w : ℝ) : Set (X d) :=
  {x | (∀ j, x j ∈ Icc w ((M:ℝ)-w)) ∧ ∃ i, (M:ℝ)-6*w ≤ x i}

theorem rim_open (d M : ℕ) (w : ℝ) : IsOpen (rim d M w) := by
  change IsOpen ({x : X d | ∀ j, x j ∈ Ioo (3*w/4) ((M:ℝ)-3*w/4)} ∩
    {x : X d | ∃ i, x i ∈ Ioi ((M:ℝ)-7*w)})
  simp only [ofPred_forall,ofPred_exists]
  exact (isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (continuous_apply j)).inter
    (isOpen_iUnion fun i => isOpen_Ioi.preimage (continuous_apply i))

theorem rim_connected (hd : 3 ≤ d) (h : Size M w) : IsConnected (rim d M w) := by
  let p : X d := fun _ => (M:ℝ)-4*w
  have hp (j : Fin d) : p j ∈ Ioo (3*w/4) ((M:ℝ)-3*w/4) := by
    unfold p
    constructor <;> linarith [h.small,h.large,h.pos]
  have hp' (j : Fin d) : (M:ℝ)-7*w < p j := by unfold p; linarith [h.pos]
  have hs : StarConvex ℝ p (rim d M w) := by
    intro y hy a b ha hb hab
    obtain ⟨i,hi⟩ := hy.2
    refine ⟨fun j => convex_Ioo _ _ (hp j) (hy.1 j) ha hb hab,i,?_⟩
    exact convex_Ioi ((M:ℝ)-7*w) (hp' i) hi ha hb hab
  let i : Fin d := ⟨0,by omega⟩
  exact (hs.isPathConnected ⟨hp,i,hp' i⟩).isConnected

theorem pad_compact (d M : ℕ) (w : ℝ) : IsCompact (pad d M w) := by
  have he : pad d M w = Icc (fun _ => w) (fun _ => (M:ℝ)-w) ∩
      ⋃ i : Fin d, {x : X d | x i ∈ Ici ((M:ℝ)-6*w)} := by
    ext x
    simp only [pad,mem_ofPred_eq,mem_iUnion,mem_inter_iff,mem_Ici]
    exact and_congr_left' ⟨fun h => ⟨fun j => (h j).1,fun j => (h j).2⟩,
      fun h j => ⟨h.1 j,h.2 j⟩⟩
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_iUnion_of_finite fun i =>
    isClosed_Ici.preimage (continuous_apply i))

theorem pad_rim (h : Size M w) : pad d M w ⊆ rim d M w := by
  intro x hx
  obtain ⟨i,hi⟩ := hx.2
  refine ⟨fun j => ?_,i,by linarith [h.pos]⟩
  constructor <;> linarith [h.pos,(hx.1 j).1,(hx.1 j).2]

theorem spot_pad : spot w true i k ⊆ pad d M w := by
  intro x hx
  have hi : (M:ℝ)-x i ≤ 6*w := hx.2.1.2
  exact ⟨hx.1,i,by linarith⟩

theorem rim_bulk : rim d M w ⊆ bulk d M w :=
  fun _ hx j => ⟨(hx.1 j).1.le,(hx.1 j).2.le⟩

theorem rim_not_core (h : Size M w) (hx : x ∈ rim d M w) : x ∉ core d M w := by
  intro h'
  obtain ⟨i,hi⟩ := hx.2
  linarith [h.pos,(h' i).2]

end Milton.P9.Central
