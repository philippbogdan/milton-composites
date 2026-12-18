import Milton.P9.PlanarLineSeparate
import Milton.P9.PlanarLineTranslate

/-!
# One geometry for the codimension-one space of released strains

The two arms and both collars move as rigid translations. Every bar
has perpendicular relative motion of its ends. In particular the
diagonal pair joins the horizontal arm to the vertical one.
-/
noncomputable section
namespace Milton.P9.Planar.Single
open Milton.Elastic Set

theorem moves (g : Size) (S : V 2) (B : ℝ) (ha : Allowed g S B)
    (E : V 2) (hE : E ∈ (Submodule.span ℝ {S})ᗮ) :
    Moves g (piece g) (rod g S) E := by
  refine ⟨motion (collarMotion g S E),compatible g E _,fun w hw ht a => ?_⟩
  have hblock (y : Pt) (hy : y ∈ g.block) : w y + linearPart E y = 0 := ht none y hy
  have hcollar (i : I) (y : Pt) (hy : y ∈ collar g i) :
      w y + linearPart E y = collarMotion g S E i := ht (some (i,false)) y hy
  have harm (i : I) (y : Pt) (hy : y ∈ arm g i) :
      w y + linearPart E y = collarMotion g S E i := ht (some (i,true)) y hy
  rcases a with ⟨i,k,β⟩|u
  · cases β
    · apply Diag.transverse_ends (q := oblique g S i k false) 0 (collarMotion g S E i)
        (lower_work ha E i)
      · exact fun z hz h => hblock _ (oblique_before (k := k) ha hz h)
      · exact fun z hz h => hcollar i _ (oblique_collar (k := k) (β := false)
          ha hz (Or.inl ⟨rfl,h⟩))
    · apply Diag.transverse_ends (q := oblique g S i k true) (collarMotion g S E i)
        (linearPart E (g.period i)) (upper_work ha E i)
      · exact fun z hz h => hcollar i _ (oblique_collar (k := k) (β := true)
          ha hz (Or.inr ⟨rfl,h⟩))
      · exact fun z hz h => Diag.across w hw _ hblock (oblique_after (k := k) ha hz h)
  · exact Diag.transverse_ends (q := link g u) (collarMotion g S E 1) (collarMotion g S E 0)
      (corner_work ha hE)
      (fun _ hz h => harm 1 _ (link_left g u hz h))
      (fun _ hz h => harm 0 _ (link_right g u hz h))

theorem ready (g : Size) (S : V 2) (B : ℝ) (ha : Allowed g S B) : Ready g S B :=
  ⟨layout ha,moves g S B ha⟩

end Milton.P9.Planar.Single
