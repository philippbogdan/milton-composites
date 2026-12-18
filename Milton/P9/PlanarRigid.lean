import Milton.P9.PlanarTranslate
import Milton.P9.PlanarSeparate

/-!
# A single layout for every multiple of the released diagonal strain

The plateaus were fixed before choosing the displacement. Every periodic
displacement matching the rigid translations gives a transverse jump on
each bar, including those crossing to the next copy of the block.
-/
noncomputable section
namespace Milton.P9.Planar.Diag
open Milton.Elastic Milton.Bounds Set

theorem moves (g : Size) (e : Pt) (he : ∀ i, |e i| ≤ 1) (t : ℝ) :
    Moves g (piece g) (rod g e) (t • diagV e) := by
  refine ⟨motion g t,compatible g e t,fun w hw ha a => ?_⟩
  have hblock (y : Pt) (hy : y ∈ g.block) :
      w y + linearPart (t • diagV e) y = 0 := ha none y hy
  have hcollar (i : I) (k : Fin g.n) (σ : Bool) (y : Pt) (hy : y ∈ collar g i k σ) :
      w y + linearPart (t • diagV e) y = collarMotion g t i σ :=
    ha (some (i,k,σ)) y hy
  rcases a with ⟨i,k,σ,u,β⟩|⟨i,h,u⟩
  · cases β
    · apply transverse_ends (q := oblique g e i k σ u false) 0 (collarMotion g t i σ)
        (lower_work g e t i σ)
      · exact fun z hz ht => hblock _ (oblique_before (k := k) (σ := σ) (u := u) he hz ht)
      · exact fun z hz ht => hcollar i k σ _
          (oblique_collar (β := false) (u := u) he hz (Or.inl ⟨rfl,ht⟩))
    · apply transverse_ends (q := oblique g e i k σ u true) (collarMotion g t i σ)
        (linearPart (t • diagV e) (g.period i))
        (upper_work g e t i σ)
      · exact fun z hz ht => hcollar i k σ _
          (oblique_collar (β := true) (u := u) he hz (Or.inr ⟨rfl,ht⟩))
      · exact fun z hz ht => across w hw _ hblock (oblique_after (k := k) (σ := σ) (u := u) he hz ht)
  · obtain ⟨k,σ,hl⟩ := link_left g i h u
    obtain ⟨l,τ,hr⟩ := link_right g i h u
    exact transverse_ends (q := link g i h u) (collarMotion g t i σ) (collarMotion g t i τ)
      ((cross_work g t i τ).trans (cross_work g t i σ).symm)
      (fun z hz ht => hcollar i k σ _ (hl z hz ht))
      (fun z hz ht => hcollar i l τ _ (hr z hz ht))

theorem ready (g : Size) (e : Pt) (he : ∀ i, |e i| ≤ 1) (_hn : ‖diagV e‖ = 1) :
    Ready g e := by
  refine ⟨layout g e he,fun E hE => ?_⟩
  rw [Submodule.orthogonal_orthogonal] at hE
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hE
  exact moves g e he t

end Milton.P9.Planar.Diag
