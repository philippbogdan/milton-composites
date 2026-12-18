import Milton.P9.MultiSweep
import Milton.P9.FacePacket

/-!
# Summing a primary pair across a whole face

Opposite shifts from each tile center restore the exact first moments
of the loads. Each of the two straight stresses has half the resultant
of the corresponding column. The load left in the middle collar has
its virtual center at the unshifted face center.
-/

noncomputable section
namespace Milton.P9.Placement
open Milton.Elastic Milton.P8 Set Pitch Axis
variable {d M : ℕ} {κ : Type} {B w η C ε δ : ℝ} {L : Lattice d}
  {P : Pitch d κ B w} {R : Submodule ℝ (V d)} {S : V d}
  {p : ℝ → ℝ} (Q : Placement P M L)

theorem primary (hC : 0 < C) (hε : 0 < ε) (hs : Sweeps d p w P.bar_radius B C ε δ)
    (k : κ) (D : Design R S) (h : Orientation D B η) (ha : Aligned D η δ)
    (a : Bool) (i : Fin d) :
    ∃ (σ : FaceTile M i → Bool → Field d) (F G : FaceTile M i → X d → ℝ) (g : X d → X d),
      (∀ l b, (P.main k D h (a,⟨i,l,b⟩)).Carries B p (max C (B/(w/16)^(d-1))) (σ l b)) ∧
      (∀ l, TileLoad i l ((M:ℝ)-6*w) ((M:ℝ)-3*w) M C (F l)) ∧
      (∀ l, TileLoad i l (3*w) (6*w) 0 C (G l)) ∧
      Packet (Q.K (k,some i)) (2*(M:ℝ)^(d-1)*ε) (facePoint M i)
        ((M:ℝ)^(d-1) • (D.hi a i - D.lo η a i)) g ∧
      ∀ x, (∑ l, ∑ b, divStress (σ l b) x) =
        perFace i F (D.lo η a i) x - perFace i G (D.hi a i) (x - step M i) + g x := by
  let j := fun (l : FaceTile M i) (b : Bool) => ((a,⟨i,l,b⟩) : MainSlot d M)
  let o := fun l b => P.center k (j l b)
  have h₁ := h.lower a i
  have h₂ := h.upper a i
  choose σ F G g hu using fun l b => hs i (o l b) _ _ (normal h₁.ne) (normal h₂.ne)
    _ _ h₁.slope h₂.slope h₁.size h₂.size (ha a i).1 (ha a i).2
  have ho (l b) : o l b i = M := Q.clear.center (lane k (j l b))
  have ht (l b) : slab i (o l b) w B (-6) 6 ⊆
      casing i (o l b) w (2*((6*B+1)*w)) :=
    (slab_casing _ _).trans (casing_large _ _ P.radius)
  have hf (l b) : ∀ x ∈ slab i (o l b) w B (-6) 6,
      ∀ z ≠ i, |x z - tileCenter i l 0 z| ≤ 1/4 :=
    fun x hx => Q.chamber.fit (lane k (j l b)) x (ht l b hx)
  have hk (l b) : slab i (o l b) w B (-1/8) (1/8) ⊆ Q.K (k,some i) :=
    Q.path.collar (lane k (j l b))
  obtain ⟨F',G',g',hF,hG,hg,hdiv⟩ := face_packet i P.pos hC hε hu ho (P.centers k a i)
    hf hk (force h₁.ne) (force h₂.ne)
  exact ⟨σ,F',G',g',fun l b => Window.carries (hu l b) P.pos le_rfl h₁.size h₂.size,
    hF,hG,hg,hdiv⟩

end Milton.P9.Placement
