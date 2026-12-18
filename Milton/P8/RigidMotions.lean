import Milton.P8.RigidReadings
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
A displacement with zero longitudinal change along every chord is an
infinitesimal rigid motion. The linearly spanned graph of its differences
is isotropic for the cross pairing. Projection onto the first factor is
then a linear isomorphism. This argument applies to any dense set in an
open region, with no regularity of the displacement assumed.
-/

noncomputable section
namespace Milton.P8.Rigid

open Milton.Elastic MeasureTheory Set Filter Topology

variable {d : ℕ} {s : Set (X d)} {u : X d → X d}

structure Motion (d : ℕ) where
  base : X d
  rot : X d →L[ℝ] X d
  skew : Spin rot

instance : CoeFun (Motion d) fun _ => X d → X d :=
  ⟨fun m x => m.base + m.rot x⟩

theorem Motion.eval (m : Motion d) (x : X d) : m x = m.base + m.rot x := rfl

theorem Motion.diff (m : Motion d) (x y : X d) : m x - m y = m.rot (x - y) := by
  rw [map_sub,Motion.eval,Motion.eval,add_sub_add_left_eq_sub]

theorem Motion.inc (m : Motion d) (x h : X d) : m (x+h) = m x + m.rot h := by
  rw [Motion.eval,Motion.eval,map_add,add_assoc]

theorem Motion.continuous (m : Motion d) : Continuous m :=
  continuous_const.add m.rot.continuous

def shiftGraph (s : Set (X d)) (u : X d → X d) (p : X d) :
    Set (X d × X d) := (fun x => (x-p,u x-u p)) '' s

theorem graph_isotropic {p : X d} (hp : p ∈ s)
    (hu : ∀ x ∈ s, ∀ y ∈ s, dotProduct (x-y) (u x-u y) = 0)
    {a b : X d × X d} (ha : a ∈ Submodule.span ℝ (shiftGraph s u p))
    (hb : b ∈ Submodule.span ℝ (shiftGraph s u p)) :
    dotProduct a.1 b.2 + dotProduct b.1 a.2 = 0 := by
  refine Submodule.span_induction₂ (p := fun x y _ _ =>
    dotProduct x.1 y.2 + dotProduct y.1 x.2 = 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ha hb
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    have ht := hu x hx y hy
    rw [← sub_sub_sub_cancel_right x y p,
      ← sub_sub_sub_cancel_right (u x) (u y) (u p),sub_dotProduct,
      dotProduct_sub (x-p) (u x-u p) (u y-u p),
      dotProduct_sub (y-p) (u x-u p) (u y-u p),hu x hx p hp,hu y hy p hp] at ht
    dsimp
    linarith only [ht]
  · simp
  · simp
  · intro x y z _ _ _ hx hy
    simp only [Prod.fst_add,Prod.snd_add,add_dotProduct,dotProduct_add]
    linarith only [hx,hy]
  · intro x y z _ _ _ hy hz
    simp only [Prod.fst_add,Prod.snd_add,add_dotProduct,dotProduct_add]
    linarith only [hy,hz]
  · intro r x y _ _ hx
    simp only [Prod.smul_fst,Prod.smul_snd,smul_dotProduct,dotProduct_smul,← smul_add,
      hx,smul_zero]
  · intro r x y _ _ hy
    simp only [Prod.smul_fst,Prod.smul_snd,smul_dotProduct,dotProduct_smul,← smul_add,
      hy,smul_zero]

theorem dense_submodule {M : Submodule ℝ (X d)} {p : X d}
    (hs : (interior (closure s)).Nonempty) (hm : ∀ x ∈ s, x-p ∈ M) : M = ⊤ := by
  let e := Homeomorph.subRight p
  have hin : closure s ⊆ e ⁻¹' (M : Set (X d)) :=
    closure_minimal (fun x hx => hm x hx) (M.isClosed_of_finiteDimensional.preimage e.continuous)
  apply M.eq_top_of_nonempty_interior'
  obtain ⟨x,hx⟩ := hs
  have hi := (interior_mono hin) hx
  rw [← e.preimage_interior] at hi
  exact ⟨e x,hi⟩

theorem motion_of_chords (hs : (interior (closure s)).Nonempty)
    (hu : ∀ x ∈ s, ∀ y ∈ s, dotProduct (x-y) (u x-u y) = 0) :
    ∃ m : Motion d, EqOn u m s := by
  obtain ⟨p,hp⟩ := (hs.mono interior_subset).of_closure
  let W := Submodule.span ℝ (shiftGraph s u p)
  let P := (LinearMap.fst ℝ (X d) (X d)).domRestrict W
  let Q := (LinearMap.snd ℝ (X d) (X d)).domRestrict W
  have hm (x) (hx : x ∈ s) : (x-p,u x-u p) ∈ W :=
    Submodule.subset_span ⟨x,hx,rfl⟩
  have hps : Function.Surjective P := by
    rw [← LinearMap.range_eq_top]
    exact dense_submodule (p := p) hs (fun x hx => ⟨⟨_,hm x hx⟩,rfl⟩)
  have hpair (x y : W) : dotProduct (P x) (Q y) + dotProduct (P y) (Q x) = 0 :=
    graph_isotropic hp hu x.2 y.2
  have hpi : Function.Injective P := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,hy⟩ := hps (Q x)
    have h := hpair x y
    rw [hx,hy,zero_dotProduct,zero_add,dotProduct_self_eq_zero] at h
    exact Subtype.ext (Prod.ext hx h)
  let e := LinearEquiv.ofBijective P ⟨hpi,hps⟩
  let A := (Q.comp e.symm.toLinearMap).toContinuousLinearMap
  have ha (x : W) : A (P x) = Q x := by
    change Q (e.symm (e x)) = Q x
    rw [e.symm_apply_apply]
  have hA : Spin A := by
    intro v
    obtain ⟨x,rfl⟩ := hps v
    rw [ha]
    linarith only [hpair x x]
  refine ⟨⟨u p - A p,A,hA⟩,?_⟩
  intro x hx
  have he : A (x-p) = u x - u p := ha ⟨_,hm x hx⟩
  rw [map_sub] at he
  change u x = u p - A p + A x
  rw [sub_add_eq_add_sub,add_sub_assoc,he,add_sub_cancel]

def stretchMap (H : V d) : X d →L[ℝ] X d :=
  LinearMap.toContinuousLinearMap {
    toFun := stretch H
    map_add' := by
      intro x y
      ext i
      simp [stretch,mul_add,Finset.sum_add_distrib]
    map_smul' := by
      intro r x
      ext i
      simp only [stretch, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _ }

theorem stretch_add (H : V d) (x y : X d) :
    stretch H (x+y) = stretch H x + stretch H y := map_add (stretchMap H) x y

theorem stretch_sub (H : V d) (x y : X d) :
    stretch H (x-y) = stretch H x - stretch H y := map_sub (stretchMap H) x y

theorem stretch_smul (H : V d) (a : ℝ) (x : X d) :
    stretch H (a • x) = a • stretch H x := map_smul (stretchMap H) a x

theorem stretch_zero (H : V d) : stretch H 0 = 0 := map_zero (stretchMap H)

def Motion.rebase (m : Motion d) (x : X d) : Motion d :=
  ⟨m x,m.rot,m.skew⟩

theorem Motion.rebase_eval (m : Motion d) (x t : X d) :
    m.rebase x t = m (x+t) := (m.inc x t).symm

theorem Motion.ext_of_eval {m n : Motion d} (he : ∀ x, m x = n x) : m = n := by
  have hb : m.base = n.base := by simpa only [Motion.eval,map_zero,add_zero] using he 0
  have hr : m.rot = n.rot := by
    apply ContinuousLinearMap.ext
    intro x
    have h := he x
    rw [Motion.eval,Motion.eval,hb] at h
    exact add_left_cancel h
  cases m with
  | mk c A ha =>
    cases n with
    | mk b B hb' =>
      change c = b at hb
      change A = B at hr
      subst b
      subst B
      rfl

theorem Motion.eq_of_agree {m n : Motion d} {L : Lattice d} {p : X d}
    (hs : (interior (closure s)).Nonempty)
    (he : ∀ x ∈ s, m (L (x-p)) = n (L (x-p))) : m = n := by
  obtain ⟨x,hx⟩ := (hs.mono interior_subset).of_closure
  let M := ((m.rot - n.rot).comp L.toContinuousLinearMap).toLinearMap.ker
  have hm : M = ⊤ := by
    apply dense_submodule (p := x) hs
    intro y hy
    change m.rot (L (y-x)) - n.rot (L (y-x)) = 0
    rw [sub_eq_zero,← sub_sub_sub_cancel_right y x p,map_sub,
      ← m.diff,← n.diff,he y hy,he x hx]
  have hr : ∀ v : X d, m.rot v = n.rot v := by
    intro v
    have hv : L.symm v ∈ M := by rw [hm]; exact Submodule.mem_top
    change m.rot (L (L.symm v)) - n.rot (L (L.symm v)) = 0 at hv
    rwa [L.apply_symm_apply,sub_eq_zero] at hv
  apply Motion.ext_of_eval
  intro v
  rw [← sub_add_cancel v (L (x-p)), add_comm, m.inc, n.inc, he x hx,hr]

def Motion.stationary (d : ℕ) : Motion d :=
  ⟨0,0, fun _ => dotProduct_zero _⟩

def Motion.add (m n : Motion d) : Motion d :=
  ⟨m.base+n.base,m.rot+n.rot,fun x => by
    rw [add_apply,dotProduct_add,m.skew,n.skew,add_zero]⟩

def Motion.smul (a : ℝ) (m : Motion d) : Motion d :=
  ⟨a • m.base,a • m.rot,fun x => by
    rw [smul_apply,dotProduct_smul,m.skew,smul_zero]⟩

theorem Motion.add_eval (m n : Motion d) (x : X d) :
    m.add n x = m x + n x := by
  change m.base+n.base+(m.rot x+n.rot x) = m.base+m.rot x+(n.base+n.rot x)
  abel

theorem Motion.smul_eval (m : Motion d) (a : ℝ) (x : X d) :
    m.smul a x = a • m x := (smul_add a m.base (m.rot x)).symm

end Milton.P8.Rigid
