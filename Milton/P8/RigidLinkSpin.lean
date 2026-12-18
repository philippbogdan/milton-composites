import Milton.P8.RigidGeometry
import Mathlib.Tactic.Module

/-!
In physical coordinates the direction of a bar is L b. Decompose a
perpendicular velocity change using the dual transverse covectors.
Each term is the action of a skew map at L b. The two ends of a bar
use the same skew maps but different centers.
-/

noncomputable section
namespace Milton.P8.Rigid
open Milton.Elastic Set MeasureTheory
open scoped NNReal

variable {d : ℕ} {L : Lattice d} {ξ x v : X d} {β : ℝ}

def reciprocal (L : Lattice d) (i : Fin d) : X d := fun j => L.symm (Pi.single j 1) i

theorem reciprocal_read (L : Lattice d) (i : Fin d) (x : X d) :
    dotProduct (reciprocal L i) (L x) = x i := by
  have hs : (∑ j, L x j • (Pi.single j 1 : X d)) = L x := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  have he := congrFun (congrArg L.symm hs) i
  rw [map_sum,L.symm_apply_apply] at he
  rw [dotProduct_comm]
  simpa only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using! he

def receiver (L : Lattice d) (v : X d) (i : Fin d) : ℝ := dotProduct v (L (Pi.single i 1))

theorem area_read (L : Lattice d) (v y : X d) :
    (∑ i, receiver L v i * y i) = dotProduct v (L y) := by
  have hs : (∑ i, y i • (Pi.single i 1 : X d)) = y := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply]
  conv_rhs => rw [← hs,map_sum,dotProduct_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,dotProduct_smul,smul_eq_mul,mul_comm]
  rfl

def turn (A B : X d) : X d →L[ℝ] X d :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => dotProduct A x • B - dotProduct B x • A
    map_add' := by
      intro x y
      rw [dotProduct_add,dotProduct_add,add_smul,add_smul]
      abel
    map_smul' := by
      intro a x
      rw [dotProduct_smul,dotProduct_smul,RingHom.id_apply,smul_sub,smul_assoc,smul_assoc] }

theorem turn_spin (A B : X d) : Spin (turn A B) := by
  intro x
  change dotProduct x (dotProduct A x • B - dotProduct B x • A) = 0
  rw [dotProduct_sub,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    dotProduct_comm x B,dotProduct_comm x A,mul_comm,sub_self]

namespace Specs
variable (P : Specs d)

def transverseDual (L : Lattice d) (i : Fin d) : X d :=
  reciprocal L i - P.b i • reciprocal L P.j

theorem transverseDual_ax (L : Lattice d) :
    P.transverseDual L P.j = 0 := by
  rw [transverseDual,P.barAx,one_smul,sub_self]

theorem transverse_read (L : Lattice d) (i : Fin d) (x : X d) :
    dotProduct (P.transverseDual L i) (L x) = x i - P.b i * x P.j := by
  rw [transverseDual,sub_dotProduct,smul_dotProduct,reciprocal_read,reciprocal_read,smul_eq_mul]

theorem transverse_decomposition (hv : dotProduct (L P.b) v = 0) :
    (∑ i ∈ Finset.univ.erase P.j, receiver L v i • P.transverseDual L i) = v := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),P.transverseDual_ax,smul_zero,sub_zero]
  ext k
  simp only [transverseDual,Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,
    reciprocal,mul_sub,Finset.sum_sub_distrib,← mul_assoc,← Finset.sum_mul,
    area_read,L.apply_symm_apply,dotProduct_single_one]
  rw [dotProduct_comm v (L P.b),hv,zero_mul,sub_zero]

end Specs
namespace Specs
variable (P : Specs d)

def folded (x : X d) (i : Fin d) := foldCoord (P.eta i / P.r) (P.raw x i)

theorem folded_bound (x : X d) (i : Fin d) : |P.folded x i| ≤ 3 :=
  foldCoord_bound _ _

theorem folded_eq (hξ : P.Offset ξ) {i : Fin d} (hi : |P.side ξ x i| ≤ 1) :
    P.folded x i = P.side ξ x i := by
  rcases hξ with rfl | rfl
  · simp only [side,Pi.zero_apply,zero_div,sub_zero] at hi ⊢
    exact foldCoord_zero (P.eta_gap i) hi
  · exact foldCoord_other (P.eta_gap i) hi

theorem turn_at (L : Lattice d) (hξ : P.Offset ξ) (β : ℝ) (i : Fin d) (x : X d) :
    turn (reciprocal L P.j) (P.transverseDual L i) (L (x - P.center ξ β)) =
      P.r • ((P.time x - β) • P.transverseDual L i - P.side ξ x i • reciprocal L P.j) := by
  change dotProduct (reciprocal L P.j) (L (x - P.center ξ β)) • P.transverseDual L i -
    dotProduct (P.transverseDual L i) (L (x - P.center ξ β)) • reciprocal L P.j = _
  rw [P.transverse_read,reciprocal_read,Pi.sub_apply,Pi.sub_apply,center,
    P.localPt_ax (y := 0) hξ β rfl,smul_sub,smul_smul,smul_smul]
  have ht : x P.j - (1/2 + P.r*β) = P.r * (P.time x-β) := by
    rw [P.time_ax x]
    ring
  have hy : x i - P.localPt ξ β 0 i - P.b i * (x P.j - (1/2 + P.r*β)) =
      P.r * P.side ξ x i := by
    simp only [side,raw,localPt,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul]
    field_simp [P.radiusPos.ne']
    ring
  rw [hy,ht]

def filament (L : Lattice d) (v : X d) (β : ℝ) (i : Fin d) (x : X d) : X d :=
  let t := P.time x - β
  let y := P.folded x i
  (receiver L v i / 32) •
    (gate t y t • P.transverseDual L i - gate t y y • reciprocal L P.j)

def conduct (L : Lattice d) (v : X d) (β : ℝ) (x : X d) : X d :=
  ∑ i ∈ Finset.univ.erase P.j, P.filament L v β i x

def transfer (L : Lattice d) (v : X d) (x : X d) : X d :=
  P.conduct L v (-16) x - P.conduct L v 16 x

def channelSpin (L : Lattice d) (v : X d) (i : Fin d) : X d →L[ℝ] X d :=
  ((receiver L v i / 32)/P.r) • turn (reciprocal L P.j) (P.transverseDual L i)

def activeSpin (L : Lattice d) (v : X d) (I : Finset (Fin d)) : X d →L[ℝ] X d :=
  ∑ i ∈ Finset.univ.erase P.j, if i ∈ I then P.channelSpin L v i else 0

theorem activeSpin_skew (L : Lattice d) (v : X d) (I : Finset (Fin d)) :
    Spin (P.activeSpin L v I) := by
  intro x
  rw [activeSpin,sum_apply,dotProduct_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ I
  · rw [ite_eq_left hi,channelSpin,smul_apply,dotProduct_smul,turn_spin,smul_zero]
  · rw [ite_eq_right hi]
    exact dotProduct_zero _

theorem conduct_eq (L : Lattice d) (v : X d) (hξ : P.Offset ξ) {I : Finset (Fin d)}
    (hy : ∀ i, |P.side ξ x i| ≤ 1)
    (hc : ∀ i, i ≠ P.j → branch I i (P.time x-β) (P.side ξ x i)) :
    P.conduct L v β x = P.activeSpin L v I (L (x - P.center ξ β)) := by
  rw [conduct,activeSpin,sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  have h := hc i (Finset.mem_erase.mp hi).1
  simp only [filament,P.folded_eq hξ (hy i)]
  by_cases hI : i ∈ I
  · simp only [branch,hI,ite_true] at h ⊢
    rw [gate_on h.1,gate_on h.2,channelSpin,smul_apply,P.turn_at L hξ,smul_smul,
      div_mul_cancel₀ _ P.radiusPos.ne']
  · simp only [branch,hI,ite_false] at h ⊢
    rw [gate_off h,gate_off h,zero_smul,zero_smul,sub_zero,smul_zero]
    rfl

end Specs
namespace Specs
variable (P : Specs d)

theorem time_lip : IsLip P.time := by
  have he : IsLip (fun x : X d => x P.j) := ⟨1,LipschitzWith.eval P.j⟩
  exact (he.sub (IsLip.const _)).div_const _

theorem raw_lip (i : Fin d) : IsLip (fun x => P.raw x i) := by
  have he (k : Fin d) : IsLip (fun x : X d => x k) := ⟨1,LipschitzWith.eval k⟩
  exact (((he i).sub (IsLip.const _)).sub
    (((he P.j).sub (IsLip.const _)).smul_const (P.b i))).div_const _

theorem filament_lip (L : Lattice d) (v : X d) (β : ℝ) (i : Fin d) :
    IsLip (P.filament L v β i) := by
  have ht := P.time_lip.sub (IsLip.const β)
  have hy : IsLip (fun x => P.folded x i) := (P.raw_lip i).foldCoord _
  exact (((ht.gate hy ht).smul_const _).sub
    ((ht.gate hy hy).smul_const _)).smul _

theorem conduct_lip (L : Lattice d) (v : X d) (β : ℝ) : IsLip (P.conduct L v β) :=
  IsLip.sum _ fun i _ => P.filament_lip L v β i

theorem transfer_lip (L : Lattice d) (v : X d) : IsLip (P.transfer L v) :=
  (P.conduct_lip L v _).sub (P.conduct_lip L v _)

theorem conduct_zero (L : Lattice d) (v : X d) (ht : P.time x - β ≤ -3) :
    P.conduct L v β x = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have h := Off.far ht (P.folded_bound x i)
  simp only [filament,gate_off h,zero_smul,sub_zero,smul_zero]

theorem transfer_zero (L : Lattice d) (v : X d) (ht : P.time x ≤ -24) :
    P.transfer L v x = 0 := by
  rw [transfer,P.conduct_zero L v (show P.time x - -16 ≤ -3 by linarith),
    P.conduct_zero L v (show P.time x - 16 ≤ -3 by linarith),sub_zero]

theorem transfer_full (hv : dotProduct (L P.b) v = 0) (ht : 24 ≤ P.time x) :
    P.transfer L v x = v := by
  rw [transfer,conduct,conduct,← Finset.sum_sub_distrib]
  refine Eq.trans ?_ (P.transverse_decomposition hv)
  apply Finset.sum_congr rfl
  intro i _
  have hl := On.far (show 6 ≤ P.time x - -16 by linarith) (P.folded_bound x i)
  have hr := On.far (show 6 ≤ P.time x - 16 by linarith) (P.folded_bound x i)
  simp only [filament,gate_on hl.1,gate_on hl.2,gate_on hr.1,gate_on hr.2]
  module

end Specs
end Milton.P8.Rigid
