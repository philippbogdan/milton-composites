import Milton.P9.FrameData
import Milton.P9.BarsOn
import Milton.P9.LargePeriod

/-!
# Cubic frames in every dimension at least three

Choose the profile, slope bound and primary widths once. Each generator
has two primary layers and a family of secondary connectors. The central
and primary stress estimates are independent of the period. The remaining
stresses are made small by a common perturbation after the arrangement
has been fixed. Only then select the common solid carrying the rigid
motions and the stress outside the open bars.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic Milton.P8 Set MeasureTheory
open scoped InnerProductSpace
variable {d : ℕ} {κ : Type} [Fintype κ] {R : Submodule ℝ (V d)} {s : κ → V d}

theorem designed_core (hd : 3 ≤ d) (hg : Generates R s) (D : ∀ k, Design R (s k))
    {ρ : ℝ} (hρ : 0 < ρ) :
    BarsOn R (fun L K => cubic L K ∧ Core L ρ ⊆ K) := by
  have hd' : 2 ≤ d := by omega
  obtain ⟨H,hH,hg'⟩ := hg
  obtain ⟨p,hp⟩ := profile_data
  obtain ⟨B,hB,ho⟩ := orient_all D
  obtain ⟨t,r,u,w,ht,hr,hrt,hu,hu',hw,hw',hn,hsep⟩ := offsets hd κ hB
  let P : Pitch d κ B w := ⟨hB,hw,hw',t,r,u,ht,hr,hrt,hu,hu',hn,hsep⟩
  obtain ⟨C,hC,hs⟩ := multi_sweep hd' hp hw hw' hB
  obtain ⟨A,_,ha⟩ := supplies_all hd hw hw' hC D
  let J := max (max (A+A) (max C (B/(w/16)^(d-1)))) ((d:ℝ)+1)
  have h₁ : A+A ≤ J := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : max C (B/(w/16)^(d-1)) ≤ J := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : (d:ℝ)+1 ≤ J := le_max_right _ _
  have hJ : 0 ≤ J := (by positivity : (0:ℝ) ≤ d+1).trans h₃
  have hB' : 0 ≤ B := zero_le_one.trans hB
  refine ⟨p,hp.smooth,hp.inside,hp.mass,hp.center,B+(Fintype.card κ:ℝ)*H*(J+(J+J)),
    by positivity,fun δ hδ => ?_⟩
  obtain ⟨N,hN⟩ := slot_count d κ
  obtain ⟨M,L,hM,hL,hopen,hinside,hcore,hl,hv,hr'⟩ := large_period hd hw hw' N ρ δ hρ hδ
  obtain ⟨Q⟩ := place hd P hM hL
  obtain ⟨η,hη,h,hf⟩ := Q.responses hd' hp hC hs h₁ h₂ h₃ D ho (ha M hM L hL hv)
  have hsmall := hr' _ inferInstance (hN M) (arrayBar (Q.windows D h)) (Q.narrow D h)
  have hb := Q.bed D h hη hopen hinside hl hsmall
  obtain ⟨c,he,hc⟩ := hb.frame hB' (add_nonneg hJ (add_nonneg hJ hJ)) hH hg' hf
  refine ⟨(κ × Slot d M) × Bool,inferInstance,c,core d M w,baseShift d w,
    arrayBar (Q.windows D h),hc,?_⟩
  rw [he]
  exact ⟨⟨M,Nat.cast_pos.mpr (by omega),hL⟩,hcore⟩

theorem regular_core (hd : 3 ≤ d) (S : Module.Basis κ ℝ R)
    (h : ∀ i j, (S i).val.val (j,j) ≠ 0 ∧ (∑ k, (S i).val.val (k,j)) ≠ 0)
    {η : ℝ} (hη : 0 < η) : BarsOn R (fun L K => cubic L K ∧ Core L η ⊆ K) :=
  designed_core hd (generates_basis S)
    (fun i => Classical.choice (Hub.design hd _ (S i).property (h i))) hη

theorem spatial_core (hd : 3 ≤ d) (_hR : R ≠ ⊥) (S : Module.Basis κ ℝ R)
    (h : ∀ i j, (S i).val.val (j,j) ≠ 0 ∧ (∑ k, (S i).val.val (k,j)) ≠ 0)
    {η : ℝ} (hη : 0 < η) : BarsOn R (fun L K => cubic L K ∧ Core L η ⊆ K) :=
  regular_core hd S h hη

theorem spatial_bars (hd : 3 ≤ d) (hR : R ≠ ⊥) (S : Module.Basis κ ℝ R)
    (h : ∀ i j, (S i).val.val (j,j) ≠ 0 ∧ (∑ k, (S i).val.val (k,j)) ≠ 0) :
    BarsAvailable R :=
  (spatial_core hd hR S h zero_lt_one).available

end Milton.P9
