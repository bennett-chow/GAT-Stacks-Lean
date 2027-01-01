import RicciFlow.CheegerNaber2015.FourManifold.Attaching.IsometryClasses
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A smooth orthogonal path preserving every symmetry that commutes with its endpoint. -/
noncomputable section
open Function Set
open scoped ContDiff
namespace DifferentialGeometry.FourManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem orthogonal_weight_swap (U : E ≃ₗᵢ[ℝ] E) (x : E) (a b : ℝ) :
    ‖a • x + b • U x‖ = ‖b • x + a • U x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_add_sq_real,norm_smul,U.norm_map,real_inner_smul_left,real_inner_smul_right]
  ring

/-- The orthogonal group has a smooth identity neighborhood that contracts within each
centralizer. The path uses two invertible complementary affine combinations of I and U. -/
theorem exists_orthogonal_centralizer_path (U : E ≃ₗᵢ[ℝ] E)
    (hc : ‖U.toContinuousLinearEquiv.toContinuousLinearMap - 1‖ < 1) :
    ∃ P : ℝ → E ≃ₗᵢ[ℝ] E, (∀ x, P 0 x = x) ∧ (∀ x, P 1 x = U x) ∧
      ContDiff ℝ ∞ (fun t => (P t).toContinuousLinearEquiv.toContinuousLinearMap) ∧
      ∀ (B : E ≃ₗᵢ[ℝ] E), (∀ x, U (B x) = B (U x)) → ∀ t x, P t (B x) = B (P t x) := by
  let A := U.toContinuousLinearEquiv.toContinuousLinearMap
  let k (t : ℝ) := (1 - Real.smoothTransition t) / 2
  let D (t : ℝ) := (1 - k t) • (1 : E →L[ℝ] E) + k t • A
  let N (t : ℝ) := k t • (1 : E →L[ℝ] E) + (1 - k t) • A
  have hk (t : ℝ) : 0 ≤ k t ∧ k t ≤ 1 := by
    dsimp only [k]
    constructor <;> linarith [Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t]
  have hD (t : ℝ) (x : E) : D t x = x + k t • (U x - x) := by
    change (1 - k t) • x + k t • U x = _
    module
  have hinj (t : ℝ) : Injective (D t) := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro x hx
    by_contra hx₀
    change D t x = 0 at hx
    rw [hD] at hx
    have he := congrArg norm (eq_neg_of_add_eq_zero_right hx)
    rw [norm_smul,norm_neg,Real.norm_eq_abs,abs_of_nonneg (hk t).1] at he
    have hl : ‖U x - x‖ ≤ ‖A - 1‖ * ‖x‖ := (A - 1).le_opNorm x
    have hlt := mul_lt_mul_of_pos_right hc (norm_pos_iff.mpr hx₀)
    nlinarith [mul_le_mul_of_nonneg_right (hk t).2 (norm_nonneg (U x - x))]
  let e (t : ℝ) := (LinearEquiv.ofInjectiveEndo (D t).toLinearMap (hinj t)).toContinuousLinearEquiv
  have he (t : ℝ) : (e t : E →L[ℝ] E) = D t := rfl
  let J (t : ℝ) := (N t).comp ((e t).symm : E →L[ℝ] E)
  have hJ (t : ℝ) (x : E) : J t (D t x) = N t x := by
    change N t ((e t).symm (e t x)) = _
    rw [(e t).symm_apply_apply]
  have hn (t : ℝ) (x : E) : ‖J t x‖ = ‖x‖ := by
    obtain ⟨y,rfl⟩ := (e t).surjective x
    change ‖J t (D t y)‖ = ‖D t y‖
    rw [hJ]
    exact orthogonal_weight_swap U y (k t) (1-k t)
  let F (t : ℝ) : E →ₗᵢ[ℝ] E := ⟨(J t).toLinearMap,hn t⟩
  let P (t : ℝ) := LinearIsometryEquiv.ofSurjective (F t)
    (LinearMap.injective_iff_surjective.mp (F t).injective)
  have hP (t : ℝ) (x : E) : P t x = J t x := rfl
  refine ⟨P,?_,?_,?_,?_⟩
  · intro x
    obtain ⟨y,rfl⟩ := (e 0).surjective x
    change J 0 (D 0 y) = D 0 y
    rw [hJ]
    have hk₀ : k 0 = 1/2 := by simp [k]
    simp only [D,N,hk₀]
    norm_num
  · intro x
    have hD₁ : D 1 x = x := by simp [hD,k]
    rw [hP,← hD₁,hJ]
    simp [N,D,k,A]
  · have hks : ContDiff ℝ ∞ k := (contDiff_const.sub Real.smoothTransition.contDiff).div_const 2
    have hDs : ContDiff ℝ ∞ D := ((contDiff_const.sub hks).smul contDiff_const).add
      (hks.smul contDiff_const)
    have hNs : ContDiff ℝ ∞ N := (hks.smul contDiff_const).add
      ((contDiff_const.sub hks).smul contDiff_const)
    have hi : ContDiff ℝ ∞ (fun t => ((e t).symm : E →L[ℝ] E)) := by
      rw [contDiff_iff_contDiffAt]
      intro t
      have h := (contDiffAt_map_inverse (n := ∞) (e t)).comp t hDs.contDiffAt
      change ContDiffAt ℝ ∞ (fun s => ContinuousLinearMap.inverse (D s)) t at h
      simpa only [← he,ContinuousLinearMap.inverse_equiv] using h
    exact hNs.clm_comp hi
  · intro B hB t x
    have hd (x : E) : D t (B x) = B (D t x) := by
      simp [D,A,hB]
    have hn' (x : E) : N t (B x) = B (N t x) := by
      simp [N,A,hB]
    obtain ⟨y,rfl⟩ := (e t).surjective x
    change J t (B (D t y)) = B (J t (D t y))
    rw [← hd,hJ,hJ,hn']

end DifferentialGeometry.FourManifold
