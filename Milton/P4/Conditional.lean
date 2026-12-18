import Milton.P4.Coarse
import Milton.P4.CoatedTrials

/-!
# A common binary cubic cell for all readings

The sampling stage fixes the selected traces. Their mean determines
the coating thickness, so the prescribed minority fraction holds
exactly before any conductivity is tested.
-/

noncomputable section
namespace Milton.P4

open Milton.P6 MeasureTheory Patch Spatial Spatial.Partition
open scoped Milton.P6 InnerProductSpace Classical

theorem witness_of_geometry (w : GeometricInput) : Witness := by
  intro N hN ε hε
  obtain ⟨L,b,x,hs,hxε,hx₁,hbN,⟨d⟩⟩ := w N hN ε hε
  obtain ⟨p,hp,hr,hr',ha⟩ := coarse_data d hs.pos
  have hL : 1 ≤ L := hs.bound
  have hl : 0 < L := by linarith
  have hc := hp.compatible hl.le
  obtain ⟨hq,hq'⟩ := hc.range hs.pos hs.small hr hr'
  let t := 1 / (48*p.total trP)
  obtain ⟨ht,ht'⟩ : 1/3 < t ∧ t < 1/2 := reciprocal_range hq hq'
  have ht₀ : 0 < t := by linarith
  have htq : t*(48*p.total trP) = 1 := div_mul_cancel₀ 1 (by linarith)
  let D := drive t (rotate (p.scalar trU))
  have he : energy D + 2*x ≤ floorValue t :=
    hc.drive_upper hs.pos hs.small hs.product hr hr' hs.gap ha ht htq
  have hx : 0 < x := hs.pos.trans_le hs.gap
  have hd : energy D ≤ 1 := by
    unfold floorValue at he
    nlinarith only [he,hx,sq_nonneg (12*t-5)]
  have hb' : b ≤ 1/2 := by linarith [hs.small]
  obtain ⟨S,hS,J,hcubic,hv,hj⟩ :=
    coated_trials hp hs.pos hb' hL hs.product ht₀ ht'.le htq hd
  have hn := hc.reference_lower hs.pos hs.small hs.product ht₀ (by linarith) htq
  have hL' : 4 ≤ 4*L^3 := by linarith [show 1 ≤ L^3 from one_le_pow₀ hL]
  have hn' := le_trans
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hL' hs.pos.le) _) hn
  obtain ⟨β,K,hK,hsl,hsc,hfloor,hw⟩ :=
    certify hs.pos hb' (by linarith only [hL']) ht ht' hx hs.high hs.weak hcubic hv he hn' hj
  exact ⟨x,b,t,β,S,K,hs.pos,hx,hxε,hx₁,hbN,ht,ht',hK,hv,hsl,hsc,hfloor,hw⟩

end Milton.P4
