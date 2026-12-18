import Milton.P8.SlabFields
import Milton.P8.SlabPack

/-!
Transfer one pair of template tests across a slab packing. The field
values on the two sides are fixed by the shared jump. An extra support
conclusion is available for the dual application.
-/
noncomputable section
namespace Milton.P8
open Milton.Elastic MeasureTheory Set Filter

variable {d : ℕ} {L : Lattice d} {i : Fin d} {n : X d} {t ε : ℝ}
variable {p : Phase} {c : Cell d} {S T : Set (X d)} {F j : V d} {z w : Field d}

def slabCost (t a b x y r s : ℝ) : ℝ :=
  t*x + (1-t)*y - (a*x+b*y) + (a*r+b*s)

theorem slabCost_mono {a b x y r r' s s' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : r ≤ r') (hs : s ≤ s') :
    slabCost t a b x y r s ≤ slabCost t a b x y r' s' :=
  add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left hr ha)
    (mul_le_mul_of_nonneg_left hs hb))

theorem SlabPack.transfer (s : SlabPack L i t ε)
    (h : Filling (fullCell L) s.patches (s.copies S T) c)
    (hL : ∀ x, L.symm x i = ∑ l, n l * x l) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (D : Tensor d) (hj : j ∈ jump p n)
    (hz : localTest p (F + (1-t) • j) z) (hw : localTest p (F - t • j) w) :
    ∃ y, primal c p F y ∧
      energy c D y = slabCost t s.a s.b (quad D (F + (1-t) • j)) (quad D (F - t • j))
        (cubeCost S D z) (cubeCost T D w) ∧
      ((∀ᵐ x ∂volume, x ∈ S → z x = 0) → (∀ᵐ x ∂volume, x ∈ T → w x = 0) →
        ∀ᵐ x ∂c.avg, x ∉ c.solid → y x = 0) := by
  let G := s.copies (F + (1-t) • j) (F - t • j)
  let v := s.copies z w
  have hpr := slabField_primal (fullCell L) hL ht ht1 F hj
  have hc : ∀ k, ∀ᵐ x ∂(fullCell L).avg, x ∈ (s.patches k).region →
      slabField L i t F j x = G k := by
    rintro (k|k)
    · exact Eventually.of_forall fun _ h => slabField_left ht1 (s.inl k h) F j
    · exact Eventually.of_forall fun _ h => slabField_right ht (s.inr k h) F j
  have hv : ∀ k, localTest p (G k) (v k) := by
    rintro (k|k)
    · exact hz
    · exact hw
  obtain ⟨y,hy,he,hs⟩ := h.glue D (A := G) (t := v) hpr hc hv
  refine ⟨y,hy,?_,?_⟩
  · have h₁ := s.total (fun k => quad D (G k))
      (x := quad D (F + (1-t) • j)) (y := quad D (F - t • j)) (fun _ => rfl) (fun _ => rfl)
    have h₂ := s.total (fun k => cubeCost (s.copies S T k) D (v k))
      (x := cubeCost S D z) (y := cubeCost T D w) (fun _ => rfl) (fun _ => rfl)
    exact he.trans (congrArg₂ (· + ·)
      (congrArg₂ (· - ·) (slabField_energy L i ht ht1 D F j) h₁) h₂)
  · intro hz' hw'
    apply hs (Eventually.of_forall fun x hx => (hx (mem_univ x)).elim)
    rintro (k|k)
    · exact hz'
    · exact hw'

end Milton.P8
