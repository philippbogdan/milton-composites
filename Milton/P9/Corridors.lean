import Milton.P9.CorridorAccess
import Milton.P9.TwoEnded
import Milton.P9.SpokeWeights

/-!
Common connected open corridors joining the middle portions of the
primary face columns to the two ends of secondary spokes. The signed
weights prescribe any desired centroid without moving a spoke into
a protected region.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic Set Collar
open scoped Classical

theorem corridors {d M : ℕ} (hd : 3 ≤ d) {κ ι γ : Type}
    [Fintype κ] [Fintype ι] [Fintype γ]
    {t s : Fin d → Fin d} {u : γ → ℝ} {B w ρ W : ℝ} {U : Set (X d)}
    (h : Chamber t s u w ρ M U) (hw : 0 < w) (hwshort : w < 1/64) (hM : 4 ≤ M)
    (hB : 1 ≤ B) (hρ : ρ = (6*B+1)*w) (hW : 0 < W)
    (A : Lane d M γ → κ) (i : ι → Fin d) (C : ι → X d) (a b : ι → κ)
    (hab : ∀ j, a j ≠ b j) (hn : ∀ k, ∃ j, k = a j ∨ k = b j) :
    ∃ (v : ℝ) (o : ι × Option (Fin d) → X d) (r : ι → Option (Fin d) → ℝ)
      (K V : κ → Set (X d)), v ≤ W ∧ (∀ j, (∑ n, r j n) = 1) ∧
      (∀ j, (∑ n, r j n • o (j,n)) = C j) ∧ Corridor t u w ρ B A i a b v o K V := by
  have c : Columns t s u w ρ B M U := ⟨h,hw,hwshort,hM,hB,hρ⟩
  let P := starts t s u ρ A
  let S := guards t s u ρ A
  have hp (k) : (P k).Finite := finite_range _
  have hi (k) : P k ⊆ U := by
    rintro _ ⟨j,rfl⟩
    exact h.ports _
  obtain ⟨o,r,ho,hfo,hr,hC⟩ := spoke_weights hd h.openU h.connected.nonempty
    (all_guards_family (A := A) (t := t) (s := s) (u := u) (ρ := ρ)) C
  have hav (j k) : o j ∉ S k := fun h' => (hfo j).2 (mem_iUnion.mpr ⟨k,h'⟩)
  have hn' (k) : ∃ j : ι × Option (Fin d), k = a j.1 ∨ k = b j.1 := by
    obtain ⟨j,hj⟩ := hn k
    exact ⟨(j,none),hj⟩
  obtain ⟨v,L,hv,hvW,hs,hg,hsep,hL,hD,hS,hl,hu,ht⟩ :=
    route_spokes hd h.openU h.connected P S hp hi guards_family start_leg
      (fun k l hkl => c.disjoint_starts k l hkl)
      (fun j => i j.1) o ho (fun j => (hfo j).1) hav
      (fun j => a j.1) (fun j => b j.1) (fun j => hab j.1) hn' B hB W hW
  let K := joined t s u w ρ B A L
  obtain ⟨V,hV,hdV⟩ := c.lift (i := fun j : ι × Option (Fin d) => i j.1)
    (a := fun j => a j.1) (b := fun j => b j.1) hv hs hg hL hD hS ht
  refine ⟨v,o,r,K,V,hvW,hr,hC,hv,fun j => (hs j).trans h.inside,
    fun j l => (h.free l).mono_left (hs j),hsep,fun k => (c.join_good k (hL k)).1,
    fun k => (hV k).1,fun k => (hV k).2.1,fun k => (hV k).2.2.1,
    fun k => (hV k).2.2.2.1,fun k _ hx => ((hV k).2.2.2.2 hx).1,hdV,?_,
    fun j _ hx => Or.inl (hl j hx),fun j _ hx => Or.inl (hu j hx),?_,?_⟩
  · intro j x hx
    exact Or.inr (mem_iUnion.mpr ⟨⟨j,rfl⟩,Or.inr hx⟩)
  · intro j k x hx hj
    obtain ⟨he,hm⟩ := (((hV k).2.2.2.2 hx).2.1 j).resolve_left (not_not.mpr hj)
    exact ⟨he,hm.le⟩
  · intro j k x hx hj
    rcases (((hV k).2.2.2.2 hx).2.2 j).resolve_left (not_not.mpr hj) with
      ⟨he,hm⟩|⟨he,hm⟩
    · exact Or.inl ⟨he,hm.le⟩
    · exact Or.inr ⟨he,hm.le⟩

end Milton.P9
