import Milton.P9.SweepPair

/-!
One pair of sweeps per tile gives two unit-mass tile pressures and
one compact collar load on the whole face. Its torque is that of the
resultant acting at the average of all the virtual tile centers.
-/
noncomputable section
namespace Milton.P9
open Milton.Elastic MeasureTheory Set Pair

theorem face_packet {d M : ℕ} (i : Fin d)
    {p : ℝ → ℝ} {w r B C ε : ℝ} {hr : 0 < r}
    (hw : 0 < w) (_hC : 0 < C) (_hε : 0 < ε)
    {m l : X d} {hm : m i = 1} {hl : l i = 1} {a b : ℝ}
    {o : FaceTile M i → Bool → X d} {σ : FaceTile M i → Bool → Field d}
    {P Q : FaceTile M i → Bool → X d → ℝ}
    {g : FaceTile M i → Bool → X d → X d}
    (h : ∀ k s, Sweep i p w r hr B C ε (o k s) m l hm hl a b
      (σ k s) (P k s) (Q k s) (g k s))
    (ho : ∀ k s, o k s i = M)
    (hpair : ∀ k, o k false + o k true = (2:ℝ) • tileCenter i k M)
    (hfit : ∀ k s, ∀ x ∈ slab i (o k s) w B (-6) 6,
      ∀ j ≠ i, |x j - tileCenter i k 0 j| ≤ 1/4)
    {K : Set (X d)} (hk : ∀ k s, slab i (o k s) w B (-1/8) (1/8) ⊆ K)
    {v u : X d} (hv : (2*a) • m = v) (hu : (2*b) • l = u) :
    ∃ (P' Q' : FaceTile M i → X d → ℝ) (G : X d → X d),
      (∀ k, TileLoad i k ((M:ℝ)-6*w) ((M:ℝ)-3*w) M C (P' k)) ∧
      (∀ k, TileLoad i k (3*w) (6*w) 0 C (Q' k)) ∧
      Packet K (2*(M:ℝ)^(d-1)*ε) (facePoint M i) ((M:ℝ)^(d-1) • (u-v)) G ∧
      ∀ x, (∑ k, ∑ s, divStress (σ k s) x) =
        perFace i P' v x - perFace i Q' u (x - step M i) + G x := by
  let R := fun k => average (P k false) (P k true)
  let T := fun k x => average (Q k false) (Q k true) (x + step M i)
  let G := fun k => g k false + g k true
  refine ⟨R,T,fun x => ∑ k, G k x,?_,?_,?_,?_⟩
  · intro k
    have ht := (lower_density (h k false)).tile (lower_density (h k true)) i k 0
      (s := M) (u := (M:ℝ)-6*w) (v := (M:ℝ)-3*w)
      (fun j => by rw [pair_center (hpair k),Pi.zero_apply,sub_zero])
      (by
        intro x hx
        rw [add_zero] at hx
        exact hx.elim (lower_inside (h k false) hw (ho k false) (hfit k false))
          (lower_inside (h k true) hw (ho k true) (hfit k true)))
    simpa only [R,add_zero] using ht
  · intro k
    exact (upper_density (h k false)).tile (upper_density (h k true)) i k (step M i)
      (s := 0) (u := 3*w) (v := 6*w)
      (fun j => by rw [pair_center (hpair k),shifted_center])
      (fun _ hx => hx.elim (upper_inside (h k false) hw (ho k false) (hfit k false))
        (upper_inside (h k true) hw (ho k true) (hfit k true)))
  · have hp (k) : Packet K (2*ε) (tileCenter i k M) (u-v) (G k) :=
      pair_packet (collar (h k false) (hk k false)) (collar (h k true) (hk k true))
        (hpair k) (pair_force hv hu)
    rw [show 2*(M:ℝ)^(d-1)*ε = (M:ℝ)^(d-1)*(2*ε) by ring]
    exact face_packet_sum i G hp
  · intro x
    simp only [perFace,R,T,G,sub_add_cancel,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => pair_div (h k) hv hu x

end Milton.P9
