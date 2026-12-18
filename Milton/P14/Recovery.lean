import Milton.Common.Lamination
import Milton.Common.Signed
import Milton.P14.Singular

/-!
Extract actual periodic cells at the prescribed fraction. One sequence
realizes both stiffness and compliance in operator norm. The positive
cells may all use the cube, even if the original closure used all lattices.
-/

noncomputable section
namespace Milton.P14
open Milton.Elastic Milton.Bounds Milton.Bounds.IsotropicPhase Milton.P8 Set MeasureTheory Filter
open scoped Topology Classical

variable {d : ℕ} {κ₁ μ₁ κ₂ μ₂ f K M : ℝ}

def recovery (d : ℕ) (κ₁ μ₁ κ₂ μ₂ f K M : ℝ) : Prop :=
  ∃ (A : ℕ → Set (T d)) (P : ℕ → Pair d),
    (∀ n, NullMeasurableSet (A n) volume ∧ volume.real (A n) = f ∧
      effective (cube d) (fun σ x F =>
        if x ∈ A n then isoCost κ₁ μ₁ σ F else isoCost κ₂ μ₂ σ F) (P n)) ∧
    Tendsto P atTop (𝓝 (localPair d K M))

theorem pair_eq_local (hd : d = 2 ∨ d = 3) {p : Pair d}
    (hp : inverses p.1 p.2) (hi : isotropic p.1 K M) : p = localPair d K M := by
  have hd' : 0 < d := by omega
  have hk := (isotropic_positive hd hp.1 hi).1
  have hm := (isotropic_positive hd hp.1 hi).2
  have h₁ : p.1 = (localPair d K M).1 := by
    change p.1 = law d (d*K) (2*M)
    rw [law_iso hd', hi.eq_iso]
  have h := local_inverses hd' (pos_of_mul_pos_right hk (by positivity))
    (pos_of_mul_pos_right hm (by norm_num))
  apply Prod.ext h₁
  ext1 F
  apply pd_injective hp.1
  rw [(hp.2.2 F).2, h₁, (h.2.2 F).2]

theorem admitted_iff_recovery (hd : d = 2 ∨ d = 3)
    (hk₁ : 0 < κ₁) (hμ₁ : 0 < μ₁) (hk₂ : 0 < κ₂) (hμ₂ : 0 < μ₂) :
    admitted (twoPhase d κ₁ μ₁ κ₂ μ₂ f) K M ↔ recovery d κ₁ μ₁ κ₂ μ₂ f K M := by
  have hd' : 0 < d := by omega
  obtain ⟨hg,hs⟩ := twoPhase_good_stable hd' hk₁ hμ₁ hk₂ hμ₂ f
  have hc := (layerDensity d).cube _ hg hs
  constructor
  · rintro ⟨p,hp,hi⟩
    rw [pair_eq_local hd ((bounds_of_good hg).2.1 _ hp) hi, hc] at hp
    obtain ⟨P,hP,hlim⟩ := mem_closure_iff_seq_limit.mp hp
    have hex (n : ℕ) : ∃ A : Set (T d),
        NullMeasurableSet A volume ∧ volume.real A = f ∧
        effective (cube d) (fun σ x F =>
          if x ∈ A then isoCost κ₁ μ₁ σ F else isoCost κ₂ μ₂ σ F) (P n) := by
      obtain ⟨_,⟨A,hA,hf,rfl⟩,he⟩ := hP n
      exact ⟨A,hA,hf,he⟩
    choose A hA using hex
    exact ⟨A,P,hA,hlim⟩
  · rintro ⟨A,P,hP,hlim⟩
    refine ⟨localPair d K M, ?_, ?_⟩
    · rw [hc]
      refine mem_closure_iff_seq_limit.mpr ⟨P,fun n => ?_,hlim⟩
      exact ⟨_,⟨A n,(hP n).1,(hP n).2.1,rfl⟩,(hP n).2.2⟩
    · change isotropic (law d (d*K) (2*M)) K M
      rw [law_iso hd']
      exact iso_isotropic ..

theorem singular_iff_recovery {p : Phase} {D : Tensor d} {x y : ℝ} :
    singularPair p D f x y ↔
      ∃ (c : ℕ → Cell d) (U : ℕ → Tensor d),
        (∀ n, (c n).frac = f ∧ response (c n) p D (U n)) ∧
        Tendsto U atTop (𝓝 (law d x y)) := by
  rw [singularPair_iff, exactClosure, mem_closure_iff_seq_limit]
  constructor
  · rintro ⟨U,hU,hlim⟩
    choose c hc using (show ∀ n, ∃ c : Cell d, c.frac = f ∧ response c p D (U n) from hU)
    exact ⟨c,U,hc,hlim⟩
  · rintro ⟨c,U,hc,hlim⟩
    exact ⟨U,fun n => ⟨c n,hc n⟩,hlim⟩

end Milton.P14
