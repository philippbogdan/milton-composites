import Milton.P8.SlabTransfer
import Milton.P8.Inserts

/-!
One laminate probe. Each child uses its own local template. The same
particle arrangement accepts all listed probes and their dual means.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set

variable {d : ℕ} {L : Lattice d} {i : Fin d} {n : X d} {t ε : ℝ}
variable {p : Phase} {c : Cell d} {S T : Set (X d)}
variable {A B U D C : Tensor d} {F j : V d}

theorem SlabPack.probe_upper (s : SlabPack L i t ε)
    (h : Filling (fullCell L) s.patches (s.copies S T) c)
    (hL : ∀ x, L.symm x i = ∑ l, n l * x l) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hC : response c p D C) (hj : j ∈ jump p n)
    (h₁ : ∃ z, localTest p (F + (1-t) • j) z ∧
      cubeCost S D z ≤ quad A (F + (1-t) • j) + ε)
    (h₂ : ∃ w, localTest p (F - t • j) w ∧
      cubeCost T D w ≤ quad B (F - t • j) + ε) :
    quad C F ≤ slabCost t s.a s.b (quad D (F + (1-t) • j)) (quad D (F - t • j))
      (quad A (F + (1-t) • j) + ε) (quad B (F - t • j) + ε) := by
  obtain ⟨z,hz,hz'⟩ := h₁
  obtain ⟨w,hw,hw'⟩ := h₂
  obtain ⟨y,hy,he,_⟩ := s.transfer h hL ht ht1 D hj hz hw
  exact ((hC.2 F).1 ⟨y,hy,rfl⟩).trans
    (he.le.trans (slabCost_mono s.a_nonneg s.b_nonneg hz' hw'))

theorem SlabPack.probe_lower (s : SlabPack L i t ε)
    (h : Filling (fullCell L) s.patches (s.copies S T) c)
    (hL : ∀ x, L.symm x i = ∑ l, n l * x l) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hD : pd D) (hC : response c p D C) (hj : layerStationary (jump p n) A B U t F j)
    (h₁ : ∃ z, localTest p.other (A (F + (1-t) • j)) z ∧
      (∀ᵐ x ∂volume, x ∈ S → z x = 0) ∧ cubeCost S D.inverse z ≤ quad A (F + (1-t) • j) + ε)
    (h₂ : ∃ w, localTest p.other (B (F - t • j)) w ∧
      (∀ᵐ x ∂volume, x ∈ T → w x = 0) ∧ cubeCost T D.inverse w ≤ quad B (F - t • j) + ε) :
    2 * quad U F - slabCost t s.a s.b (quad D.inverse (A (F + (1-t) • j)))
      (quad D.inverse (B (F - t • j))) (quad A (F + (1-t) • j) + ε)
      (quad B (F - t • j) + ε) ≤ quad C F := by
  obtain ⟨z,hz,hsz,hz'⟩ := h₁
  obtain ⟨w,hw,hsw,hw'⟩ := h₂
  obtain ⟨k,hk,hx,hy⟩ := hj.dual_jumps
  rw [← hx] at hz
  rw [← hy] at hw
  obtain ⟨y,hpr,he,hs⟩ := s.transfer h hL ht ht1 D.inverse hk hz hw
  have hd : dual c p (U F) y := ⟨hpr,hs hsz hsw⟩
  have hl := dual_bound hD hC hd F
  rw [he,hx,hy,← quad] at hl
  exact (sub_le_sub_left (slabCost_mono s.a_nonneg s.b_nonneg hz' hw') _).trans hl

end Milton.P8

