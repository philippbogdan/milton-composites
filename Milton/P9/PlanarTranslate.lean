import Milton.P9.PlanarLinks

/-!
# Compatible translations for the diagonal release

The block has translation zero in its own copy. Across a face it moves
by the macroscopic strain applied to the period. The signed translations
of the last two collars agree at their common corner. All other contacts
between rigid pieces are within one collar.
-/
noncomputable section
namespace Milton.P9.Planar.Diag
open Milton.Elastic Milton.Bounds Set
variable {g : Size} {i : I} {t : ℝ} {e x : Pt}

def travel (g : Size) (t : ℝ) := t * g.M / η g

def collarMotion (g : Size) (t : ℝ) (i : I) (σ : Bool) : Pt :=
  xy i (-(sgn σ) * travel g t) (travel g t)

def motion (g : Size) (t : ℝ) : Patch g → Pt
  | none => 0
  | some (i,_,σ) => collarMotion g t i σ

theorem same_motion (t : ℝ) {a b : Patch g}
    (ha : x ∈ piece g a) (hb : x ∈ piece g b) : motion g t a = motion g t b := by
  rcases a with _|⟨i,k,σ⟩ <;> rcases b with _|⟨j,l,τ⟩ <;> simp only [piece,motion] at *
  · exact (collar_block hb ha).elim
  · exact (collar_block ha hb).elim
  rcases dir_cases i j with he|he
  · subst j
    obtain ⟨rfl,rfl⟩ := collar_unique ha hb
    rfl
  · subst j
    have hσ := collar_corner ha hb.1
    have hτ := collar_corner hb (by simpa only [perp_perp] using ha.1)
    subst σ τ
    simp [collarMotion,sgn,xy_swap]

theorem compatible (g : Size) (e : Pt) (t : ℝ) :
    compatibleMotion g.L (piece g) (t • diagV e) (motion g t) := by
  intro a b x ha n hb
  have he := shifted_rep_eq (n := n) (piece_stay g b hb)
  rw [shifted_rep_self (piece_stay g a ha)] at he
  have hz : g.L (fun j => ↑(n j)) = 0 := by
    apply add_left_cancel (a := x)
    rw [add_zero,← he]
  rw [← he] at hb
  rw [hz,show linearPart (t • diagV e) 0 = 0 by funext j; simp [linearPart],add_zero]
  exact same_motion t hb ha

theorem linear_period (g : Size) (e : Pt) (t : ℝ) (i : I) :
    linearPart (t • diagV e) (g.period i) = xy i (t*g.M*e i) 0 := by
  have hv (j k : I) : (diagV e).val (j,k) = if j = k then e j else 0 := rfl
  funext j
  fin_cases i <;> fin_cases j <;>
    simp [linearPart,hv,Size.period,xy] <;> ring

theorem across (w : Pt → Pt) (hw : periodic g.L w) (E : V 2)
    (hb : ∀ y ∈ g.block, w y + linearPart E y = 0) (hx : x - g.period i ∈ g.block) :
    w x + linearPart E x = linearPart E (g.period i) := by
  let y := x - g.period i
  have he : x = y + g.period i := (sub_add_cancel x _).symm
  have h : w (y + g.period i) = w y := by
    rw [g.period_eq]
    exact hw _ _
  have hl : linearPart E (y + g.period i) = linearPart E y + linearPart E (g.period i) := by
    funext j
    simp [linearPart,mul_add,Finset.sum_add_distrib]
  rw [he,h,hl,← add_assoc,hb _ hx,zero_add]

theorem xy_work (i : I) (a b s : ℝ) : xy i a b ⬝ᵥ ray i s = a + b*s := by
  fin_cases i <;> simp [dotProduct,Fin.sum_univ_two,xy,ray]
  ring

theorem lower_work (g : Size) (e : Pt) (t : ℝ) (i : I) (σ : Bool) :
    collarMotion g t i σ ⬝ᵥ ray i (slope g e i σ false) = (0 : Pt) ⬝ᵥ ray i (slope g e i σ false) := by
  rw [collarMotion,xy_work,zero_dotProduct]
  simp [slope]
  ring

theorem upper_work (g : Size) (e : Pt) (t : ℝ) (i : I) (σ : Bool) :
    linearPart (t • diagV e) (g.period i) ⬝ᵥ ray i (slope g e i σ true) =
      collarMotion g t i σ ⬝ᵥ ray i (slope g e i σ true) := by
  rw [linear_period,collarMotion,xy_work,xy_work]
  have hη := eta_pos g
  simp [slope,travel]
  field_simp
  ring

theorem cross_work (g : Size) (t : ℝ) (i : I) (σ : Bool) :
    collarMotion g t i σ ⬝ᵥ ray (perp i) 0 = travel g t := by
  rw [collarMotion,← xy_swap,xy_work]
  ring

theorem transverse_ends {q : Bar 2} {E : V 2} {w : Pt → Pt} (u v : Pt)
    (he : v ⬝ᵥ q.b = u ⬝ᵥ q.b)
    (hl : ∀ z ∈ barBox 2, z q.i ≤ -3/4 → w (q.point z) + linearPart E (q.point z) = u)
    (hr : ∀ z ∈ barBox 2, 3/4 ≤ z q.i → w (q.point z) + linearPart E (q.point z) = v) :
    q.ends E w := by
  refine ⟨u,v-u,by rw [sub_dotProduct,he,sub_self],fun z hz => ⟨hl z hz,?_⟩⟩
  intro h
  rw [add_sub_cancel]
  exact hr z hz h

end Milton.P9.Planar.Diag
