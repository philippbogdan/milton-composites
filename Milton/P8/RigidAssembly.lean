import Milton.P8.RigidOrbits
import Milton.P8.RigidLink

/-!
Finite hub systems and periodic repetitions of their active steps.
The open neighborhood is independent of the applied load and includes
every candidate direction, even when inactive.
-/

noncomputable section
namespace Milton.P8.Rigid
open Milton.Elastic Set MeasureTheory Filter Topology Metric

variable {d k N : ℕ} {L : Lattice d} {E : Fin k → Finset (Dir d)}
variable {b : Fin k → Dir d → X d} {x : X d}

abbrev Active (E : Fin k → Finset (Dir d)) :=
  {p : Fin k × Dir d // p.2 ∈ E p.1}

structure Network (L : Lattice d) (E : Fin k → Finset (Dir d))
    (b : Fin k → Dir d → X d) where
  part : Active E → Set (X d)
  rule : ∀ e, Template L (step e.val.2) (b e.val.1 e.val.2) (part e)

theorem network_exists [NeZero d] (hd : dimOK d) (L : Lattice d)
    (hb : ∀ h, ∀ i ∈ E h, b h i (axis i) ≠ 0) : Nonempty (Network L E b) := by
  choose M hM using fun e : Active E =>
    templates d hd L e.val.2 (b e.val.1 e.val.2) (hb _ _ e.property)
  exact ⟨M,hM⟩

namespace Network

variable (D : Network L E b)

def frame (N : ℕ) : Set (X d) :=
  ⋃ (e : Active E) (j : Fin N),
    orbit N (hub d e.val.1 + (j.val:ℝ) • step e.val.2) (D.part e)

theorem frame_mem : x ∈ D.frame N ↔
    ∃ (e : Active E) (j : Fin N) (z : Fin d → ℤ),
      x - start N e.val.1 e.val.2 j.val z ∈ D.part e := by
  simp only [frame,orbit,mem_iUnion,mem_preimage,start]

theorem frame_closed (N : ℕ) : IsClosed (D.frame N) :=
  isClosed_iUnion_of_finite fun e => isClosed_iUnion_of_finite fun _ =>
    orbit_closed _ _ (D.rule e).compact

theorem frame_regular (N : ℕ) : volume (frontier (D.frame N)) = 0 := by
  apply regular_iUnion_of_closed (D.frame_closed N)
  intro e
  apply regular_iUnion_of_closed (isClosed_iUnion_of_finite fun _ =>
    orbit_closed _ _ (D.rule e).compact)
  exact fun _ => orbit_regular _ _ (D.rule e).compact (D.rule e).regular

theorem frame_shift (N : ℕ) : OnGrid N (fun x => x ∈ D.frame N) :=
  union_shift fun _ => union_shift fun _ => orbit_shift _ _ _

theorem local_bound {e : Active E} (hx : x ∈ D.part e) : ‖x‖ ≤ 2 :=
  Thin.bound (D.rule e).thin (step_norm _) hx

theorem frame_zone (N : ℕ) : D.frame N ⊆ zone d k N := by
  intro x hx
  obtain ⟨e,j,z,hx⟩ := D.frame_mem.mp hx
  simp only [zone,mem_iUnion,mem_ball,dist_eq_norm]
  exact ⟨_,_,_,z,(D.local_bound hx).trans_lt (by norm_num)⟩

end Network
end Milton.P8.Rigid
