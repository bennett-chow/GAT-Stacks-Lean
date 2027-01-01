/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Operator.OrderedDifferentialForm.TwoCoordinateHessianHeat
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel
import RicciFlow.Geometry.Flow.RicciFlow.SolutionInterval

/-! # An actual nonnegative ordinary Jacobian heat charge

The original two coordinates and metric determine this density. The positive
regularization retains critical points. Its domination of the absolute heat
residual is produced by the actual Ricci-flow/caloric equations, rather than
assumed as a supplier. This is the ordinary-density form of Bamler III,
arXiv:2009.03243v2, `eq_omega_l_def` and `eq_square_omega_Kato_Lp_bound`.
-/
set_option autoImplicit false
noncomputable section
open Bundle Set Manifold DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Operator
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The actual ordered differential two-form norm, regularized by `b²`.
At `b=0` it is the original area Jacobian, including at critical points. -/
def regularizedOrderedTwoJacobian (g : ℝ → SmoothRiemannianMetric I M)
    (y : Fin 2 → ℝ → M → ℝ) (b t : ℝ) (x : M) : ℝ :=
  Real.sqrt (normSq0S (g t) x 2 (orderedDifferentialTensor y t x) / 2 + b ^ 2)

/-- The actual forward heat residual on the specified original closed band. -/
def orderedTwoJacobianHeatResidual (g : ℝ → SmoothRiemannianMetric I M)
    (y : Fin 2 → ℝ → M → ℝ) (c d b t : ℝ) (x : M) : ℝ :=
  derivWithin (fun r => regularizedOrderedTwoJacobian g y b r x) (Icc c d) t -
    laplacian (LeviCivita (g t)) (g t) (regularizedOrderedTwoJacobian g y b t) x

/-- A fully computed ordinary charge on the same metric and coordinates.
The two Hessians always belong to the ORIGINAL coordinates. -/
def orderedTwoJacobianHeatCharge (g : ℝ → SmoothRiemannianMetric I M)
    (y : Fin 2 → ℝ → M → ℝ) (c d b t : ℝ) (x : M) : ℝ :=
  2 * (normSq0S (g t) x 2 (hessTensorAt (g t) (y 0 t) x) +
    normSq0S (g t) x 2 (hessTensorAt (g t) (y 1 t) x)) -
      orderedTwoJacobianHeatResidual g y c d b t x

/-- The regularization error is at most b uniformly, without independence,
nonvanishing, or smoothness assumptions on the coordinates. -/
theorem regularizedOrderedTwoJacobian_sub_unregularized_mem_Icc
    (g : ℝ → SmoothRiemannianMetric I M) (y : Fin 2 → ℝ → M → ℝ)
    {b : ℝ} (hb : 0 ≤ b) (t : ℝ) (x : M) :
    regularizedOrderedTwoJacobian g y b t x -
      regularizedOrderedTwoJacobian g y 0 t x ∈ Icc (0 : ℝ) b := by
  let P := normSq0S (g t) x 2 (orderedDifferentialTensor y t x) / 2
  have hP : 0 ≤ P := div_nonneg (normSq0S_nonneg _ _ _ _) (by norm_num)
  have h0 : regularizedOrderedTwoJacobian g y 0 t x = Real.sqrt P := by
    simp only [regularizedOrderedTwoJacobian, zero_pow (by decide : 2 ≠ 0), add_zero, P]
  have h1 : regularizedOrderedTwoJacobian g y b t x = Real.sqrt (P + b ^ 2) := rfl
  rw [h0, h1]
  constructor
  · exact sub_nonneg.mpr (Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg b]))
  · have hsq0 := Real.sq_sqrt hP
    have hsq1 := Real.sq_sqrt (add_nonneg hP (sq_nonneg b))
    have hprod := mul_nonneg (Real.sqrt_nonneg P) hb
    have hh : Real.sqrt (P + b ^ 2) ≤ Real.sqrt P + b := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) hb)).mp
      nlinarith only [hsq0, hsq1, hprod]
    linarith only [hh]
end RicciFlow.Geometry.Operator

namespace DifferentialGeometry.PDE.RicciFlow
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [I.Boundaryless]

/-- The actual Ricci-flow/caloric pair produces a nonnegative ordinary
charge dominating its whole absolute regularized heat residual. No tensor
regularity, source bound, or desired charge inequality is an input. -/
theorem IsSolutionOn.orderedTwoJacobianHeatCharge_dominates
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} (hS : IsSolutionOn S)
    (y : Fin 2 → ℝ → M → ℝ) {c d : ℝ} (hcd : c < d)
    (hJ : Icc c d ⊆ J.regular)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞
      (Function.uncurry (y i)) (Icc c d ×ˢ (univ : Set M)))
    (hheat : ∀ i t, t ∈ Icc c d → ∀ x : M,
      HasDerivWithinAt (fun r => y i r x)
        (laplacian (LeviCivita (S.base.metric t)) (S.base.metric t) (y i t) x)
        (Icc c d) t)
    {b : ℝ} (hb : 0 < b) (t : ℝ) (ht : t ∈ Icc c d) (x : M) :
    |orderedTwoJacobianHeatResidual S.base.metric y c d b t x| ≤
      orderedTwoJacobianHeatCharge S.base.metric y c d b t x ∧
        0 ≤ orderedTwoJacobianHeatCharge S.base.metric y c d b t x := by
  have hg := hS.isRicciFlowOn_Icc
    (hS.smoothMetric.locallySmoothOn_of_subset_regular hJ)
    (hJ.trans J.regular_subset) (Ioo_subset_Icc_self.trans hJ)
  have hh := regularized_orderedDifferentialTensor_two_heat_le_hessian
    S.base.metric y c d hcd hg hy hheat x t ht (sq_pos_of_pos hb)
  let Hsum := normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (y 0 t) x) +
    normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (y 1 t) x)
  let R := orderedTwoJacobianHeatResidual S.base.metric y c d b t x
  have hH : 0 ≤ Hsum := add_nonneg (normSq0S_nonneg _ _ _ _) (normSq0S_nonneg _ _ _ _)
  change R ≤ Hsum at hh
  have hdom : |R| ≤ 2 * Hsum - R := by
    by_cases hR : 0 ≤ R
    · rw [abs_of_nonneg hR]
      linarith only [hh]
    · rw [abs_of_nonpos (lt_of_not_ge hR).le]
      linarith only [hH]
  exact ⟨hdom, (abs_nonneg R).trans hdom⟩
end DifferentialGeometry.PDE.RicciFlow
