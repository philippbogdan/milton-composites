import Milton.P9.PlanarCornerProfile
import Milton.P9.PlanarUniform

/-!
# Uniform control of the corner potential

At fixed collar width the two cutoffs and the pair of beam profiles
are fixed. After grouping the terms of D the varying slope contains
only the inverse period. This keeps the jet bound uniform as the
number of tiles tends to infinity.
-/

noncomputable section
namespace Milton.P9.Planar.Single
open Milton.Elastic Milton.P11 Set Filter Topology
open scoped ContDiff
variable (s : Size) (S : V 2)

section Bounds
variable {A : Type} (g : A → Size) (X : A → Pt)
  (ha : ∀ j, (g j).a = s.a) (hx : ∀ j i, |X j i| ≤ 1/8)

theorem cornerSlope_bound : Limited (fun j => -step S / (g j).M) := by
  apply Limited.of_bound (B := |step S|)
  intro j
  rw [abs_div,abs_neg,abs_of_pos (g j).mpos]
  exact div_le_self (abs_nonneg _) (by linarith [(g j).two])

include hx in
theorem D_control : Controlled X (fun j => D (g j) S) := by
  have hc (i : I) : Controlled X (fun _ z => z i) :=
    Controlled.coord (Limited.of_bound (B := 1/8) (fun j => hx j i))
  exact (((cornerSlope_bound S g).on X |>.mul ((hc 0).add (hc 1))).add
    (Controlled.const X (-step S / 2))).cong fun j z => by rw [D_affine,transverse_sum]

include hx in
theorem fixedBeam_control (u : Bool) :
    Controlled X (fun _ z => beam s.ρ (center s u) (transverse 0 (-1) z)) := by
  have h := Scalar.compact (beam_smooth s.ρ (center s u))
    (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
  have ht (j : A) : linearArg 0 1 1 0 (X j) ∈ Icc (-1) 1 := by
    simp only [linearArg,perp_zero,one_mul,add_zero,mem_Icc]
    constructor <;> linarith [abs_le.mp (hx j 0),abs_le.mp (hx j 1)]
  exact (Controlled.scalar (X := X) h 0 (Limited.const 1) (Limited.const 1)
    (fun _ => 0) ht).cong (fun _ z => by simp [linearArg,transverse_sum])

include ha hx in
theorem beamPair_control :
    Controlled X (fun j z => beamPair (g j) S (transverse 0 (-1) z)) := by
  have hc (u : Bool) : Limited (fun j => (-step S / 2 + (-step S / (g j).M) * center s u)
      / (center s true - center s false)) := by
    simp only [div_eq_mul_inv (b := center s true - center s false)]
    exact ((Limited.const _).add ((cornerSlope_bound S g).mul
      (Limited.const _))).mul (Limited.const _)
  have hb := fixedBeam_control s X hx
  apply (((hc true).on X |>.mul (hb false)).sub ((hc false).on X |>.mul (hb true))).cong
  intro j z
  simp only [beamPair,combine,Size.ρ,center,ha j]

include ha hx in
theorem Z_control : Controlled X (fun j => Z (g j) S) := by
  have hc (i : I) : Controlled X (fun j z => C (g j) (z i)) := by
    have hh := Scalar.tails (sm_C s) (l := 3*s.a) (r := 4*s.a) (v := 1)
      (fun _ => C_zero s) (fun _ => C_one s) (by norm_num)
    exact (Controlled.shift (X := X) hh i (fun _ => 0) (fun _ => Set.mem_univ _)).cong
      (fun j z => by simp only [C,ha j,sub_zero])
  have he (i : I) : Controlled X (fun j z => ξ (g j) (z i)) := by
    have hh := Scalar.tails (sm_ξ s) (l := s.a/2) (r := s.a) (v := 1)
      (fun _ => ξ_zero s) (fun _ => ξ_one s) (by norm_num)
    exact (Controlled.shift (X := X) hh i (fun _ => 0) (fun _ => Set.mem_univ _)).cong
      (fun j z => by simp only [ξ,ha j,sub_zero])
  have hd := D_control S g X hx
  have hb : Controlled X (fun j => cornerBase (g j) S) :=
    (((Controlled.const X 1).sub (hc 0)).mul ((Controlled.const X 1).sub (hc 1))).mul hd
  exact hb.add (((he 0).mul (he 1)).mul (((hd.sub (beamPair_control s S g X ha hx))).sub hb))

end Bounds

theorem Z_bound :
    ∃ B, 1 ≤ B ∧ ∀ g : Size, g.a = s.a → ∀ x : Pt, (∀ i, |x i| ≤ 1/8) → Jet B (Z g S) x := by
  let A := {p : Size × Pt // p.1.a = s.a ∧ ∀ i, |p.2 i| ≤ 1/8}
  obtain ⟨B,hB,h⟩ := Z_control s S (fun j : A => j.1.1) (fun j : A => j.1.2)
    (fun j => j.2.1) (fun j => j.2.2)
  exact ⟨B,hB,fun g ha x hx => h ⟨(g,x),ha,hx⟩⟩

end Milton.P9.Planar.Single
