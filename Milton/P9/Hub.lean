import Milton.P9.Design
import Milton.Common.Isotropic

/-!
# Common translations for all the faces of a spatial stress

The spoke directions are the columns of dI−11ᵀ, normalized to have
axial component one. Their column sum is zero. The required projections
of the hub displacement are compatible precisely because the imposed
strain does zero work against the retained stress. A translation along
the all-ones vector adjusts the displacement on each individual face
without changing its projection onto that spoke.
-/

noncomputable section
namespace Milton.P9
open Milton.Elastic
open scoped InnerProductSpace
variable {d : ℕ} {R : Submodule ℝ (V d)}

theorem column_smul (t : ℝ) (S : V d) (i : Fin d) : column (t • S) i = t • column S i := rfl

theorem column_add (S T : V d) (i : Fin d) : column (S+T) i = column S i + column T i := rfl

theorem column_sub (S T : V d) (i : Fin d) : column (S-T) i = column S i - column T i := rfl

theorem generates_basis {κ : Type} [Fintype κ] (S : Module.Basis κ ℝ R) :
    Generates R (fun k => (S k).val) := by
  let f : κ → V d →L[ℝ] ℝ := fun k =>
    ((S.coord k).comp R.orthogonalProjectionOnto.toLinearMap).toContinuousLinearMap
  refine ⟨∑ k, ‖f k‖,Finset.sum_nonneg fun k _ => norm_nonneg (f k),fun H hH => ?_⟩
  let v : R := ⟨H,hH⟩
  refine ⟨fun k => S.repr v k,?_,?_⟩
  · intro k
    have h : ‖f k‖ ≤ ∑ l, ‖f l‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (f j)) (Finset.mem_univ k)
    rw [← Real.norm_eq_abs]
    have he : S.repr v k = f k H := by
      change S.coord k v = S.coord k (R.orthogonalProjectionOnto v.val)
      rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    change ‖S.repr v k‖ ≤ _
    rw [he]
    exact ((f k).le_opNorm H).trans (mul_le_mul_of_nonneg_right h (norm_nonneg H))
  · have he := congrArg R.subtype (S.sum_repr v)
    simpa only [map_sum,map_smul] using! he.symm

namespace Hub

def D (d : ℕ) : V d :=
  ⟨WithLp.toLp 2 (fun a => (if a.1 = a.2 then (d:ℝ) else 0) - 1),by
    intro i j
    change (if i = j then (d:ℝ) else 0) - 1 = (if j = i then (d:ℝ) else 0) - 1
    simp only [eq_comm (a := i)]⟩

theorem D_apply (i j : Fin d) :
    column (D d) i j = (if j = i then (d:ℝ) else 0) - 1 := rfl

theorem D_axis (i : Fin d) : column (D d) i i = (d:ℝ) - 1 := by simp [D_apply]

theorem D_total (d : ℕ) : (∑ i, column (D d) i) = 0 := by
  funext j
  simp [Finset.sum_apply,D_apply,Finset.sum_sub_distrib]

theorem dot_D (x : X d) (i : Fin d) :
    x ⬝ᵥ column (D d) i = (d:ℝ) * x i - ∑ j, x j := by
  simp only [dotProduct,D_apply,mul_sub,mul_ite,mul_zero,mul_one,Finset.sum_sub_distrib]
  simp [mul_comm]

theorem one_dot_D (i : Fin d) : (1 : X d) ⬝ᵥ column (D d) i = 0 := by simp [dot_D]

theorem work (E S : V d) : (∑ i, column E i ⬝ᵥ column S i) = ⟪E,S⟫_ℝ := by
  rw [inner_eq_sum,Finset.sum_comm]
  rfl

theorem translations (hd : 3 ≤ d) (S E : V d) (he : ⟪E,S⟫_ℝ = 0)
    (hc : ∀ i, (∑ j, S.val (j,i)) ≠ 0) (η : ℝ) (hη : 0 < η) :
    ∃ (U : Fin d → X d) (v : X d), ∀ i,
      (U i - v) ⬝ᵥ column (D d) i = 0 ∧
      U i ⬝ᵥ (column S i - η • column (D d) i) = 0 ∧
      (column E i - U i) ⬝ᵥ column S i = 0 := by
  have hd' : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd₀ : (d:ℝ) ≠ 0 := (zero_lt_one.trans hd').ne'
  have hd₁ : (d:ℝ)-1 ≠ 0 := sub_ne_zero.mpr hd'.ne'
  let F := fun i => column E i ⬝ᵥ column S i
  let v : X d := fun i => (F i / η) / d
  have hv : (∑ i, v i) = 0 := by
    unfold v F
    rw [← Finset.sum_div,← Finset.sum_div,work,he,zero_div,zero_div]
  have hv' (i) : v ⬝ᵥ column (D d) i = F i / η := by
    rw [dot_D,hv,sub_zero]
    exact mul_div_cancel₀ _ hd₀
  let α := fun i => (F i / η) / ((d:ℝ)-1)
  let β := fun i => (F i - α i * S.val (i,i)) / (∑ j, S.val (j,i))
  let U := fun i => α i • (Pi.single i 1 : X d) + β i • (1 : X d)
  have hu (i) : U i ⬝ᵥ column (D d) i = F i / η := by
    dsimp only [U]
    rw [add_dotProduct,smul_dotProduct,smul_dotProduct,
      one_dot_D,single_dotProduct,D_axis]
    simp only [one_mul,smul_eq_mul,mul_zero,add_zero]
    exact div_mul_cancel₀ _ hd₁
  have hu' (i) : U i ⬝ᵥ column S i = F i := by
    have hc' : (1 : X d) ⬝ᵥ column S i = ∑ j, S.val (j,i) := by
      simp [dotProduct,column]
    dsimp only [U]
    rw [add_dotProduct,smul_dotProduct,smul_dotProduct,hc',single_dotProduct,one_mul]
    change α i * S.val (i,i) + β i * (∑ j, S.val (j,i)) = _
    unfold β
    rw [div_mul_cancel₀ _ (hc i),add_sub_cancel]
  refine ⟨U,v,fun i => ⟨?_,?_,?_⟩⟩
  · rw [sub_dotProduct,hu,hv',sub_self]
  · rw [dotProduct_sub,hu',dotProduct_smul,hu,smul_eq_mul,mul_div_cancel₀ _ hη.ne',sub_self]
  · rw [sub_dotProduct,hu']
    exact sub_self _

theorem design (hd : 3 ≤ d) (S : V d) (hs : S ∈ R)
    (h : ∀ i, S.val (i,i) ≠ 0 ∧ (∑ j, S.val (j,i)) ≠ 0) :
    Nonempty (Design R S) := by
  have hd₁ : (d:ℝ)-1 ≠ 0 := sub_ne_zero.mpr
    (show (1:ℝ) < d by exact_mod_cast (show 1 < d by omega)).ne'
  let a := (1/2:ℝ)
  have ha : a+a = 1 := by norm_num [a]
  refine ⟨⟨fun _ => a • S,fun _ => a • D d,fun i => ((d:ℝ)-1)⁻¹ • column (D d) i,
    fun _ => (d:ℝ)-1,?_,?_,?_,?_,?_,?_⟩⟩
  · rw [← add_smul,ha,one_smul]
  · intro _ i
    exact mul_ne_zero (show a ≠ 0 by norm_num [a]) (h i).1
  · intro _
    simp only [column_smul,← Finset.smul_sum,D_total,smul_zero]
  · intro i
    rw [Pi.smul_apply,D_axis,smul_eq_mul,inv_mul_cancel₀ hd₁]
  · intro i
    rw [column_smul,← add_smul,ha,one_smul,smul_inv_smul₀ hd₁]
  · intro E hE η hη
    have he : ⟪E,S⟫_ℝ = 0 :=
      (real_inner_comm _ _).trans ((Submodule.mem_orthogonal _ _).mp hE S hs)
    obtain ⟨U,v,hU⟩ := translations hd S E he (fun i => (h i).2) η hη
    refine ⟨U,v,fun i => ⟨?_,fun s => ⟨?_,?_⟩⟩⟩
    · rw [dotProduct_smul,(hU i).1,smul_zero]
    · rw [column_sub,column_smul,column_smul,column_smul,smul_comm η a,← smul_sub,
        dotProduct_smul,(hU i).2.1,smul_zero]
    · rw [column_smul,dotProduct_smul,(hU i).2.2,smul_zero]

end Hub
end Milton.P9
