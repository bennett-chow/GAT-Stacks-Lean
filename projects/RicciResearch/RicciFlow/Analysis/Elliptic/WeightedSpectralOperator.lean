/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.SpectralScalarL2
import RicciFlow.Analysis.Sobolev.CompactSpectralInclusion
import RicciFlow.Analysis.Elliptic.WeightedSmoothPoisson
import RicciFlow.Geometry.Operator.WeightedGroundState
import RicciFlow.Geometry.Operator.WeightedPoissonMap

/-! The normalized weighted Laplacian as a bounded operator between the
canonical scalar Sobolev spaces. Its leading part is a conjugated shifted
Laplacian and its remaining terms factor through compact Sobolev inclusion. -/

noncomputable section
open MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Geometry.Operator RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The conjugated shifted Laplacian, before its zeroth-order and averaging
corrections are added. -/
def weightedPoissonHsPrincipalEquiv (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (k : ℕ) :
    TensorHs g 0 0 ((k + 2 : ℕ) : ℝ) ≃L[ℝ] TensorHs g 0 0 (k : ℝ) :=
  (scalarHsSmoothMulEquiv g (k + 2) (weightedGroundState f) (weightedGroundState (-f))
    (weightedGroundState_mul_neg f)).trans
    ((TensorHs.castEquiv
      (by push_cast; ring : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2)).toContinuousLinearEquiv.trans
      ((tensorOneSubLaplacianEquiv g 0 0 (k : ℝ)).toContinuousLinearEquiv.trans
        (scalarHsSmoothMulEquiv g k (weightedGroundState (-f)) (weightedGroundState f)
          (fun x => by rw [mul_comm]; exact weightedGroundState_mul_neg f x))))

private def weightedPoissonCorrection (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) : C^∞⟮I, M; ℝ⟯ :=
  weightedGroundState (-f) *
    ⟨ΔG g (weightedGroundState f), Δ_g_contMDiff g (weightedGroundState f)⟩ - 1

/-- The bounded correction at a single Sobolev level: a smooth potential
and the actual weighted averaging operator. -/
def weightedPoissonHsLowerOrder (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (k : ℕ) : TensorHs g 0 0 (k : ℝ) →L[ℝ] TensorHs g 0 0 (k : ℝ) :=
  appHs g 0 0 k (scalarCc g (weightedPoissonCorrection g f)) +
    (scalarHsMean g (expNegDensity f) (by positivity : (0 : ℝ) ≤ (k : ℝ))).smulRight
      (smoothScalarToHs g (k : ℝ) 1)

/-- The normalized weighted Laplacian `L_f + Pi_f` from order `k+2` to
order `k`, on Sobolev spaces defined by the fixed metric `g`. -/
def weightedPoissonHsOperator (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (k : ℕ) :
    TensorHs g 0 0 ((k + 2 : ℕ) : ℝ) →L[ℝ] TensorHs g 0 0 (k : ℝ) :=
  (weightedPoissonHsPrincipalEquiv g f k).toContinuousLinearMap +
    (weightedPoissonHsLowerOrder g f k).comp
      (tensorHsInclusion (by exact_mod_cast Nat.le_add_right k 2))

private theorem principal_smooth (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (k : ℕ) (u : C^∞⟮I, M; ℝ⟯) :
    weightedPoissonHsPrincipalEquiv g f k (smoothScalarToHs g ((k + 2 : ℕ) : ℝ) u) =
      smoothScalarToHs g (k : ℝ) (weightedGroundState (-f) *
        (weightedGroundState f * u -
          ⟨ΔG g (weightedGroundState f * u), Δ_g_contMDiff g (weightedGroundState f * u)⟩)) := by
  change appHs g 0 0 k (scalarCc g (weightedGroundState (-f)))
    (tensorOneSubLaplacianEquiv g 0 0 (k : ℝ)
      (TensorHs.castEquiv (by push_cast; ring : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2)
        (appHs g 0 0 (k + 2) (scalarCc g (weightedGroundState f))
          (smoothScalarToHs g ((k + 2 : ℕ) : ℝ) u)))) = _
  rw [appHs_smoothScalarToHs, castEquiv_smoothScalarToHs,
    tensorOneSubLaplacianEquiv_smoothScalarToHs]
  exact appHs_smoothScalarToHs g k _ _

private theorem lowerOrder_smooth (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (k : ℕ) (u : C^∞⟮I, M; ℝ⟯) :
    weightedPoissonHsLowerOrder g f k (smoothScalarToHs g (k : ℝ) u) =
      smoothScalarToHs g (k : ℝ) (weightedPoissonCorrection g f * u +
        (∫ x, expNegDensity f x * u x ∂riemannianVolumeMeasure I M g) • 1) := by
  change appHs g 0 0 k (scalarCc g (weightedPoissonCorrection g f)) _ +
    scalarHsMean g (expNegDensity f) _ (smoothScalarToHs g (k : ℝ) u) •
      smoothScalarToHs g (k : ℝ) 1 = _
  rw [appHs_smoothScalarToHs, scalarHsMean_smoothScalarToHs, map_add, map_smul]

/-- Exact agreement with the geometric weighted Laplacian and averaging
term on the dense space of smooth functions. -/
theorem weightedPoissonHsOperator_smooth (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) (k : ℕ) (u : C^∞⟮I, M; ℝ⟯) :
    weightedPoissonHsOperator g f k (smoothScalarToHs g ((k + 2 : ℕ) : ℝ) u) =
      smoothScalarToHs g (k : ℝ) (positiveWeightedLaplacianLinear g f u +
        (∫ x, expNegDensity f x * u x ∂riemannianVolumeMeasure I M g) • 1) := by
  change weightedPoissonHsPrincipalEquiv g f k _ +
    weightedPoissonHsLowerOrder g f k (tensorHsInclusion _ _) = _
  rw [tensorHsInclusion_smoothScalarToHs, principal_smooth, lowerOrder_smooth, ← map_add]
  apply congrArg (smoothScalarToHs g (k : ℝ))
  ext x
  have h := positiveWeightedLaplacian_groundState g f u x
  have hab := weightedGroundState_mul_neg f x
  change weightedGroundState (-f) x * (weightedGroundState f x * u x -
    ΔG g (weightedGroundState f * u) x) +
      ((weightedGroundState (-f) x * ΔG g (weightedGroundState f) x - 1) * u x +
        (∫ y, expNegDensity f y * u y ∂riemannianVolumeMeasure I M g) * 1) =
      positiveWeightedLaplacian g f u x +
        (∫ y, expNegDensity f y * u y ∂riemannianVolumeMeasure I M g) * 1
  linear_combination -weightedGroundState (-f) x * h +
    (u x + positiveWeightedLaplacian g f u x) * hab

/-- The difference from the explicit principal isomorphism is compact. -/
theorem weightedPoissonHsOperator_sub_principal_isCompactOperator
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (k : ℕ) :
    IsCompactOperator (weightedPoissonHsOperator g f k -
      (weightedPoissonHsPrincipalEquiv g f k).toContinuousLinearMap) := by
  let J : TensorHs g 0 0 ((k + 2 : ℕ) : ℝ) →L[ℝ] TensorHs g 0 0 (k : ℝ) :=
    tensorHsInclusion (by exact_mod_cast Nat.le_add_right k 2)
  let e := (TensorHs.castEquiv (g := g) (r := 0) (s := 0)
    (by push_cast; ring : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2)).toContinuousLinearEquiv
  have hJeq : J = (tensorHsInclusion (show (k : ℝ) ≤ (k : ℝ) + 2 by linarith)).comp
      e.toContinuousLinearMap := by
    ext u : 1
    ext i
    simp only [J, ContinuousLinearMap.comp_apply, tensorHsInclusion_coeff_apply]
    rfl
  have hJ : IsCompactOperator J := by
    rw [hJeq]
    exact (tensorHsInclusion_add_two_isCompactOperator g 0 0 (k : ℝ)).comp_clm
      e.toContinuousLinearMap
  have hcompact : IsCompactOperator ((weightedPoissonHsLowerOrder g f k).comp J) :=
    hJ.clm_comp (weightedPoissonHsLowerOrder g f k)
  have heq : weightedPoissonHsOperator g f k -
      (weightedPoissonHsPrincipalEquiv g f k).toContinuousLinearMap =
      (weightedPoissonHsLowerOrder g f k).comp J := by
    change _ + _ - _ = _
    exact add_sub_cancel_left _ _
  rw [heq]
  exact hcompact

end RicciFlow.Analysis
