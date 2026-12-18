import Milton.P8.Coordinates
import Milton.P8.Upper

/-! The n-dimensional strict tuning argument uses only finitely many
nearby targets and finitely many prescribed loads. A common stress mean
A x is used for every perturbed insert, so all dual fields can be glued. -/

noncomputable section
namespace Milton.P8.Tune
open Milton.Elastic Filter Topology Set
open scoped InnerProductSpace

variable {d : ℕ} {p : Phase} {A B D : Tensor d} {f t : ℝ}

/-- Exact second-order term in the inverse quadratic reading. -/
theorem inverse_perturb (hp : pd (A + t • B)) (x : V d) :
    quad (A + t • B).inverse (A x) =
      quad A x - t * quad B x + t^2 * quad (A + t • B).inverse (B x) := by
  let T := A + t • B
  have he : A x = T x - t • B x := by
    simp only [T,add_apply,smul_apply,add_sub_cancel_right]
  have hu : quad T.inverse (T x) = quad T x := by
    unfold quad
    rw [inverse_apply hp,real_inner_comm]
  have hv : ⟪T x,T.inverse (t • B x)⟫_ℝ = t * quad B x := by
    change ⟪(A + t • B) x,(A + t • B).inverse (t • B x)⟫_ℝ = _
    rw [← hp.1,apply_inverse hp,v_inner_smul_right,quad]
  change quad T.inverse (A x) = _
  rw [he,quad_sub_vec (inverse_pd hp).1,hu,hv,quad_smul_vec]
  dsimp only [T]
  rw [quad_add,quad_smul]
  ring

private theorem eventually_pos {ι : Type*} {l : Filter ι} {U : ι → Tensor d}
    (ha : pd A) (ht : Tendsto U l (𝓝 A)) (hu : ∀ᶠ k in l, selfAdj (U k)) :
    ∀ᶠ k in l, pd (U k) := by
  classical
  let V k := if selfAdj (U k) then U k else A
  have hv : ∀ k, selfAdj (V k) := by
    intro k
    unfold V
    split
    · assumption
    · exact ha.1
  have he : U =ᶠ[l] V := hu.mono (fun k hk => (ite_eq_left hk).symm)
  filter_upwards [eventually_pd ha (ht.congr' he) hv, he] with k hk hk'
  rwa [hk']

theorem eventually_strict {ι : Type*} {l : Filter ι} {U : ι → Tensor d} {g : ι → ℝ}
    (ha : pd A) (hs : strictBound p D f A) (hf : 0 < f) (hf1 : f < 1)
    (ht : Tendsto U l (𝓝 A)) (hg : Tendsto g l (𝓝 f)) (hu : ∀ k, selfAdj (U k)) :
    ∀ᶠ k in l, 0 < g k ∧ g k < 1 ∧ pd (U k) ∧ strictBound p D (g k) (U k) := by
  obtain ⟨_,R,M,hR,hm,hp⟩ := hs
  have h0 := hg.eventually_const_lt hf
  have h1 := hg.eventually_lt_const hf1
  have hlim := tendsto_upper hR.1 (moment_psd hm) hf hf1 tendsto_const_nhds hg
  have hadj : ∀ᶠ k in l, selfAdj (upper R (g k) M - U k) := by
    filter_upwards [h0,h1] with k hk hk'
    exact selfAdj_sub (upper_selfAdj hR.1 (moment_psd hm) hk hk') (hu k)
  filter_upwards [h0,h1,eventually_pd ha ht hu,eventually_pos hp (hlim.sub ht) hadj]
    with k hk hk' hpk hs'
  exact ⟨hk,hk',hpk,pd_psd hpk,R,M,hR,hm,hs'⟩

def sign (b : Bool) : ℝ := if b then 1 else -1

/-- All states in the collection have the strict gap. The common
dual readings agree with the tangent linear cost up to t times an
arbitrarily small uniform tolerance. -/
structure Nearby (p : Phase) (D : Tensor d) (f : ℝ) (A : Tensor d) (a : ℝ) (B : Tensor d)
    {ι : Type} (F : ι → V d) (t δ : ℝ) : Prop where
  frac_pos : 0 < f + t*a
  frac_lt : f + t*a < 1
  positive : pd (A + t • B)
  bound : strictBound p D (f + t*a) (A + t • B)
  dual : ∀ i, quad (A + t • B).inverse (A (F i)) ≤
    quad A (F i) - t * quad B (F i) + t * δ

theorem nearby_eventually {ι : Type} [Finite ι] {δ : ℝ}
    (ha : pd A) (hs : strictBound p D f A) (hf : 0 < f) (hf1 : f < 1)
    (a : ℝ) (hB : selfAdj B) (F : ι → V d) (hδ : 0 < δ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Nearby p D f A a B F t δ := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hA : Tendsto (fun t : ℝ => A + t • B) (𝓝[>] 0) (𝓝 A) := by
    have hz : A + (0 : ℝ) • B = A := by
      rw [show (0:ℝ) • B = 0 from zero_smul ℝ B, add_zero]
    simpa only [hz] using (ht.smul (tendsto_const_nhds (x := B))).const_add A
  have hg : Tendsto (fun t : ℝ => f + t * a) (𝓝[>] 0) (𝓝 f) := by
    simpa using (ht.mul_const a).const_add f
  have hu := eventually_strict ha hs hf hf1 hA hg (fun t => selfAdj_add ha.1 (selfAdj_smul t hB))
  have hc : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i,
      t * quad (A + t • B).inverse (B (F i)) < δ := by
    apply eventually_all.mpr
    intro i
    have he := ht.mul (((continuous_quad (B (F i))).tendsto A.inverse).comp
      (tendsto_inverse ha hA))
    exact he.eventually_lt_const (by simpa using hδ)
  filter_upwards [hu,hc,self_mem_nhdsWithin] with t ht' he ht0
  obtain ⟨h0,h1,hp,hb⟩ := ht'
  refine ⟨h0,h1,hp,hb, fun i => ?_⟩
  rw [inverse_perturb hp]
  exact add_le_add_right (by rw [sq,mul_assoc]; exact
    (mul_lt_mul_of_pos_left (he i) (show 0 < t from ht0)).le) _

theorem nearby_exists {ι : Type} [Finite ι] {δ : ℝ}
    (ha : pd A) (hs : strictBound p D f A) (hf : 0 < f) (hf1 : f < 1)
    (a : ι → ℝ) (B : ι → Tensor d) (hB : ∀ i, selfAdj (B i))
    (F : ι → V d) (hδ : 0 < δ) :
    ∃ t : ℝ, 0 < t ∧ ∀ i b, Nearby p D f A (sign b * a i) (sign b • B i) F t δ := by
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i b,
      Nearby p D f A (sign b * a i) (sign b • B i) F t δ :=
    eventually_all.mpr fun i => eventually_all.mpr fun b =>
      nearby_eventually ha hs hf hf1 _ (selfAdj_smul _ (hB i)) F hδ
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  exact (hp.and h).exists

end Milton.P8.Tune
