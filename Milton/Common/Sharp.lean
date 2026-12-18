import Milton.Common.Isotropize
import Milton.Common.Sections

/-!
Recover the entire isotropic section in physical units from the four
independent families of variational measurements. The bulk endpoints
enter only via exclusion outside their range and witnesses at both ends.
-/

noncomputable section
namespace Milton.Bounds

open Milton.Elastic Milton.P8 Set

variable {d : ℕ} {A : Family d}

/-- Eigenvalue coordinates, with isotropy imposed after tensor closure. -/
def region (A : Family d) : Set Plane :=
  {x | ∃ K M, admitted A K M ∧ x = (d * K, 2 * M)}

theorem admitted_region {K M : ℝ} (h : admitted A K M) :
    ((d:ℝ) * K, 2 * M) ∈ region A :=
  ⟨K,M,h,rfl⟩

theorem region_iff (hd : 0 < d) (K M : ℝ) :
    ((d:ℝ) * K, 2 * M) ∈ region A ↔ admitted A K M := by
  refine ⟨?_,admitted_region⟩
  rintro ⟨K',M',h,e⟩
  have hK : K = K' := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd.ne') (congrArg Prod.fst e)
  have hM : M = M' := mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) (congrArg Prod.snd e)
  rwa [hK,hM]

theorem positive_region (hd : d = 2 ∨ d = 3)
    (hi : ∀ p ∈ pairs A, inverses p.1 p.2) : Positive (region A) := by
  rintro x ⟨K,M,⟨p,hp,hiso⟩,rfl⟩
  exact isotropic_positive hd (hi p hp).1 hiso

theorem isotropic_turn {C : Tensor d} {K M : ℝ} (hp : pd C) (hi : isotropic C K M)
    {R : Mat d} (hR : rotation R) : turn R hR C = C := by
  apply tensor_ext (pd_turn hR hp).1 hi.1
  intro F
  rw [quad_turn, hi.2, hi.2, hR.inner_pullback, hR.trace_pullback]

private def fixed (d : ℕ) : Set (Pair d) :=
  {p | ∀ r : {R : Mat d // rotation R}, turnPair r.val r.property p = p}

private theorem closed_fixed (d : ℕ) : IsClosed (fixed d) := by
  apply closed_forall
  intro r
  exact isClosed_eq (continuous_turnPair r.property) continuous_id

theorem compact_region (hd : d = 2 ∨ d = 3) (hc : IsCompact (pairs A))
    (hi : ∀ p ∈ pairs A, inverses p.1 p.2) : IsCompact (region A) := by
  obtain ⟨B⟩ := loads_nonempty hd
  let f := fun p => (bulkRead .plus p, shearRead B .plus p)
  have he : region A = f '' (pairs A ∩ fixed d) := by
    ext x
    have hf (p : Pair d) (hp : p ∈ pairs A) (K M : ℝ) (hh : isotropic p.1 K M) :
        f p = (d * K, 2 * M) :=
      Prod.ext (isotropic_bulkRead (by omega) (hi _ hp) hh .plus)
        (isotropic_shearRead hd (hi _ hp) hh B .plus)
    constructor
    · rintro ⟨K,M,⟨p,hp,hiso⟩,rfl⟩
      refine ⟨p,⟨hp,?_⟩,hf _ hp K M hiso⟩
      intro r
      have he := isotropic_turn (hi _ hp).1 hiso r.property
      have hinv := inverses_turn r.property (hi _ hp)
      rw [he] at hinv
      refine Prod.ext he ?_
      change turn r.val r.property p.2 = p.2
      apply ContinuousLinearMap.ext
      intro F
      apply pd_injective (hi _ hp).1
      rw [(hinv.2.2 F).2, ((hi _ hp).2.2 F).2]
    · rintro ⟨p,⟨hp,hf'⟩,rfl⟩
      obtain ⟨K,M,hiso⟩ := isotropic_of_rotation (by omega) (hi p hp).1.1
        (fun R hR => congrArg Prod.fst (hf' ⟨R,hR⟩))
      exact ⟨K,M,⟨p,hp,hiso⟩,hf _ hp K M hiso⟩
  rw [he]
  exact (hc.inter_right (closed_fixed d)).image
    ((continuous_bulkRead _).prodMk (continuous_shearRead _ _))

theorem blends_region (hd : d = 2 ∨ d = 3) (hc : IsCompact (pairs A))
    (hi : ∀ p ∈ pairs A, inverses p.1 p.2) (hr : rotationStable (pairs A))
    (hm : mixable (pairs A)) : Blends (region A) := by
  rintro x ⟨K,M,⟨p,hp,hip⟩,rfl⟩ y ⟨K',M',⟨u,hu,hiu⟩,rfl⟩ t ht
  have hd' : 0 < d := by omega
  obtain ⟨B⟩ := loads_nonempty hd
  obtain ⟨m,hmem,k,hl⟩ := hm.mix hd' hp hu ht
  obtain ⟨z,hz,⟨k₀,m₀,hiz⟩,hread⟩ := isotropize hd B hc hi hr hm hmem
  refine ⟨(d*k₀,2*m₀),⟨k₀,m₀,⟨z,hz,hiz⟩,rfl⟩,fun σ => ?_⟩
  have hx := (hread σ).1.trans (hl.bulk σ)
  have hy := (hread σ).2.trans (hl.shear B σ)
  rw [isotropic_bulkRead hd' (hi _ hz) hiz,
    isotropic_bulkRead hd' (hi _ hp) hip, isotropic_bulkRead hd' (hi _ hu) hiu] at hx
  rw [isotropic_shearRead hd (hi _ hz) hiz, isotropic_shearRead hd (hi _ hp) hip,
    isotropic_shearRead hd (hi _ hu) hiu] at hy
  exact ⟨hx,hy⟩

theorem lowerBounds_region (hd : d = 2 ∨ d = 3) (hc : IsCompact (pairs A))
    (hi : ∀ p ∈ pairs A, inverses p.1 p.2) (hr : rotationStable (pairs A))
    (hm : mixable (pairs A)) (B : Loads d) (ε η : Sign) {r : ℝ} (h : 0 ≤ r) :
    lowerBounds (reading B ε η r '' pairs A) =
      lowerBounds (weights ε η r '' region A) := by
  ext v
  constructor
  · intro hv
    rintro _ ⟨_,⟨K,M,⟨p,hp,hiso⟩,rfl⟩,rfl⟩
    exact (hv (mem_image_of_mem _ hp)).trans_eq (isotropic_reading hd (hi p hp) hiso B ε η r)
  · intro hv
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨u,hu,⟨K,M,hiso⟩,hle⟩ := isotropize hd B hc hi hr hm hp
    have hmem : (d*K,2*M) ∈ region A := ⟨K,M,⟨u,hu,hiso⟩,rfl⟩
    have hle' : v ≤ reading B ε η r u := by
      rw [isotropic_reading hd (hi _ hu) hiso]
      exact hv (mem_image_of_mem _ hmem)
    refine hle'.trans ?_
    rw [reading_eq, reading_eq]
    exact add_le_add (mul_le_mul_of_nonneg_left (hle ε).1 h) (hle η).2

/-- Common reduction for both positive-solid problems. -/
theorem sharp_of (hd : d = 2 ∨ d = 3) (A : Family d) {lo hi : ℝ}
    (hall : realizesAll A) (hc : IsCompact (pairs A))
    (hp : ∀ p ∈ pairs A, inverses p.1 p.2)
    (hr : rotationStable (pairs A)) (hm : mixable (pairs A))
    (hs : ∀ B ε η r, 0 ≤ r → lowerBounds (costs A B ε η r) =
      lowerBounds (reading B ε η r '' pairs A))
    (hout : ∀ K M, admitted A K M → K ∈ Icc lo hi)
    (hlo : ∃ M, admitted A lo M) (hhi : ∃ M, admitted A hi M) :
    sharp A lo hi := by
  have hd₀ : 0 < d := by omega
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd₀
  obtain ⟨m₀,h₀⟩ := hlo
  obtain ⟨m₁,h₁⟩ := hhi
  have hcR := compact_region hd hc hp
  have hpR := positive_region hd hp
  have hmR := blends_region hd hc hp hr hm
  have hl := admitted_region h₀
  have hu := admitted_region h₁
  have hlo' : 0 < lo := pos_of_mul_pos_right (hpR _ hl).1 hd'.le
  refine ⟨hall,hlo',(hout _ _ h₀).2,loads_nonempty hd,hout,fun B => ?_⟩
  let H := fun ε η r => sInf (weights ε η r '' region A)
  have hh : Supports (region A) H := supports_inf hcR hpR ⟨_,hl⟩
  refine ⟨H,?_,?_⟩
  · intro ε η r hr'
    change IsGreatest (lowerBounds _) _
    rw [hs B ε η r hr', lowerBounds_region hd hc hp hr hm B ε η hr']
    exact hh ε η r hr'
  · intro K hK
    obtain ⟨⟨a,b⟩,h,he⟩ := fill_fst hcR hpR hmR hl hu
      (mul_le_mul_of_nonneg_left hK.1 hd'.le) (mul_le_mul_of_nonneg_left hK.2 hd'.le)
    change a = (d:ℝ)*K at he
    subst a
    obtain ⟨L,hL,horder,hiff⟩ := signed_section hcR hpR hmR hh h
    refine ⟨L,hL,?_⟩
    have hi' : 1 / (2 * L .minus) = (L .minus)⁻¹ / 2 := by
      rw [one_div, mul_inv_rev, div_eq_mul_inv]
    rw [hi']
    refine ⟨div_le_div_of_nonneg_right horder (by norm_num),fun M => ?_⟩
    rw [← region_iff hd₀, hiff, mem_Icc, mem_Icc, div_le_iff₀ (by norm_num : (0:ℝ) < 2),
      le_div_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm M 2]

end Milton.Bounds
