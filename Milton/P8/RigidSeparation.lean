import Milton.P8.RigidNear
import Milton.P8.RigidIndex

/-!
Exact separation of the periodic framework at grid scale. All estimates
use the supremum norm in lattice coordinates.
-/
noncomputable section
namespace Milton.P8.Rigid
open Milton.Elastic

namespace Grid

variable {d : ℕ} {a b x y : X d} {i i' : Dir d} {t : ℝ}

def NearEnd (a : X d) (i : Dir d) (x : X d) : Prop :=
  ∃ p, EndsAt a (step i) p ∧ ‖x-p‖ ≤ 1/8

theorem interior_param (hx : ‖(x-a)-t • step i‖ ≤ 1/100)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hn : ¬NearEnd a i x) :
    1/10 ≤ t ∧ t ≤ 9/10 := by
  constructor
  · by_contra! h
    exact hn ⟨a,Or.inl rfl,by linarith only [h,near_left ht hx]⟩
  · by_contra! h
    exact hn ⟨a+step i,Or.inr rfl,by linarith only [h,near_right ht' hx]⟩

theorem end_propagate (ha : Point a) (hb : Point b)
    (hn : NearEnd a i x) (hy : Along b (step i') y) (hxy : ‖x-y‖ ≤ 1/100) :
    ∃ p, EndsAt a (step i) p ∧ EndsAt b (step i') p ∧ ‖x-p‖ ≤ 1/4 ∧ ‖y-p‖ ≤ 1/4 := by
  obtain ⟨p,hp,hpx⟩ := hn
  have hg : Point p := by
    rcases hp with rfl | rfl
    · exact ha
    · exact ha.next i
  have hpy : ‖y-p‖ ≤ 1/4 := by
    refine (triangle y x p).trans ?_
    rw [norm_sub_rev y x]
    linarith only [hxy,hpx]
  exact ⟨p,hp,point_end hb hg hy hpy,hpx.trans (by norm_num),hpy⟩

theorem steps (hd : dimOK d) (ha : Point a) (hb : Point b)
    (hx : Along a (step i) x) (hy : Along b (step i') y) (hxy : ‖x-y‖ ≤ 1/100) :
    (a = b ∧ i = i') ∨
      ∃ p, EndsAt a (step i) p ∧ EndsAt b (step i') p ∧ ‖x-p‖ ≤ 1/4 ∧ ‖y-p‖ ≤ 1/4 := by
  by_cases he : NearEnd a i x
  · exact Or.inr (end_propagate ha hb he hy hxy)
  by_cases hf : NearEnd b i' y
  · obtain ⟨p,hpb,hpa,hpy,hpx⟩ := end_propagate hb ha hf hx (by rwa [norm_sub_rev])
    exact Or.inr ⟨p,hpa,hpb,hpx,hpy⟩
  obtain ⟨t,ht,ht',hx⟩ := hx
  obtain ⟨s,hs,hs',hy⟩ := hy
  obtain ⟨htl,htu⟩ := interior_param hx ht ht' he
  obtain ⟨hsl,hsu⟩ := interior_param hy hs hs' hf
  let v := t • step i - s • step i'
  have h : ‖(a-b)+v‖ ≤ 3/100 := by
    rw [show (a-b)+v = ((x-y) - ((x-a)-t • step i)) + ((y-b)-s • step i') by
      unfold v; abel]
    exact (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
      (add_le_add hxy hx)) hy).trans (by norm_num))
  have hv : ‖v‖ ≤ 9/10 := (step_difference_le i i' ht hs).trans (max_le htu hsu)
  have hab : a = b := by
    apply ha.eq hb
    have hle := (norm_sub_le (a-b+v) v).trans (add_le_add h hv)
    rw [add_sub_cancel_right] at hle
    exact hle.trans_lt (by norm_num)
  rw [hab,sub_self,zero_add] at h
  exact Or.inl ⟨hab,step_difference_small hd htl hsl h⟩

end Grid

theorem grid_separation (d : ℕ) (hd : dimOK d) : GridSeparation d := by
  intro k N hk hN h h' i i' j j' z z' x y a b hx hy hxy
  have ha : Grid.Point a := Grid.Point.start _ _ _ _ _
  have hb : Grid.Point b := Grid.Point.start _ _ _ _ _
  have hnear := Grid.steps hd ha hb hx hy hxy
  refine ⟨?_,hnear⟩
  rcases hnear with ⟨hab,_⟩ | ⟨p,hpa,hpb,_⟩
  · exact Grid.vertex_index hd hk hN hab
  · obtain ⟨m,hm⟩ := Grid.vertex_of_end hpa
    obtain ⟨n,hn⟩ := Grid.vertex_of_end hpb
    exact Grid.vertex_index hd hk hN (hm.symm.trans hn)

end Milton.P8.Rigid
