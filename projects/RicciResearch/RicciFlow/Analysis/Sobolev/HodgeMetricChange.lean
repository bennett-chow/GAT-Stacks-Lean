/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CovariantMetricEquiv
import RicciFlow.Analysis.Sobolev.HodgeInclusion

/-!
# Reference-metric independence of the Hodge Sobolev operator

The entire Hodge operator, including its connection and Ricci terms, is
conjugated by the canonical change of reference metric. The geometric metric
in the equation is retained throughout.
-/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.DifferentialForm
open RicciFlow.Geometry.Hodge RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Sobolev

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- The complete geometric one-form Hodge operator on an integer Sobolev scale. -/
def hodgeOneFormHs (q g : SmoothRiemannianMetric I M) (n : ℕ) :
    TensorHs q 0 1 ((n + 2 : ℕ) : ℝ) →L[ℝ] TensorHs q 0 1 (n : ℝ) :=
  (covariantRoughLaplacianHs q g 1 n).comp
      (tensorHsInclusion (by norm_num : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ))) -
    (appHs q 1 1 n (ricciCovectorCoefficient q g)).comp
      (tensorHsInclusion (by exact_mod_cast Nat.le_add_right n 2 :
        (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ)))

/-- The complete operator agrees with the principal-plus-lower-order
decomposition used by the evolution construction. -/
theorem hodgeOneFormHs_eq_principal_add_lower (q g : SmoothRiemannianMetric I M)
    (n : ℕ) (u : TensorHs q 0 1 ((n + 2 : ℕ) : ℝ)) :
    hodgeOneFormHs q g n u =
      covariantPrincipalPartHs q g 1 n
          (tensorHsInclusion (by norm_num : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ)) u) +
        hodgeOneFormLowerOrderHs q g n
          (tensorHsInclusion (by norm_num : (n : ℝ) + 1 ≤ ((n + 2 : ℕ) : ℝ)) u) := by
  simp only [hodgeOneFormHs, covariantRoughLaplacianHs, hodgeOneFormLowerOrderHs,
    _root_.sub_apply, _root_.add_apply, ContinuousLinearMap.comp_apply]
  abel

private theorem hodge_core (q g : SmoothRiemannianMetric I M) (n : ℕ)
    (T : SmoothCcTensor q 0 1) :
    hodgeOneFormHs q g n (ccTensorToHs q 1 ((n + 2 : ℕ) : ℝ) T) =
      ccTensorToHs q 1 (n : ℝ) (tensorCoreMetricEquiv g q 0 1
        (rawTensorConnLapSmooth g 0 1 (tensorCoreMetricEquiv q g 0 1 T))) -
      ccTensorToHs q 1 (n : ℝ)
        (operatorFieldApply q 1 1 (ricciCovectorCoefficient q g) T) := by
  simp only [hodgeOneFormHs, _root_.sub_apply, ContinuousLinearMap.comp_apply,
    tensorHsInclusion_ccTensorToHs, covariantRoughLaplacianHs_apply_ccTensorToHs,
    appHs_apply_ccTensorToHs]

/-- On smooth one-forms this is the actual exterior Hodge Laplacian
`-(d delta + delta d)`, with the geometric metric `g`. -/
theorem hodgeOneFormHs_exterior (q g : SmoothRiemannianMetric I M) (n : ℕ)
    (alpha : DifferentialForm I M 1) :
    let A := AlternatingSection.toMultilinearSection
      (F := E) (E := (TangentSpace I : M → Type _)) alpha
    hodgeOneFormHs q g n
        (ccTensorToHs q 1 ((n + 2 : ℕ) : ℝ) (compactCovariantTensor q A)) =
      ccTensorToHs q 1 (n : ℝ) (compactCovariantTensor q
        (AlternatingSection.toMultilinearSection (F := E)
          (E := (TangentSpace I : M → Type _)) (hodgeLaplacianOne g alpha))) := by
  intro A
  rw [hodgeOneFormHs_eq_principal_add_lower, tensorHsInclusion_ccTensorToHs,
    tensorHsInclusion_ccTensorToHs]
  exact hodgeLaplacianOne_sobolev_decomposition q g n alpha

/-- Changing only the reference metric commutes with the actual Hodge
operator on the entire Sobolev domain. -/
theorem covariantHsMetricEquiv_hodgeOneFormHs (q q' g : SmoothRiemannianMetric I M)
    (n : ℕ) (u : TensorHs q 0 1 ((n + 2 : ℕ) : ℝ)) :
    covariantHsMetricEquiv q q' 1 n (hodgeOneFormHs q g n u) =
      hodgeOneFormHs q' g n (covariantHsMetricEquiv q q' 1 (n + 2) u) := by
  refine (ccToHsLin_dense q 1 (by positivity : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ))).induction_on
    u (isClosed_eq ((covariantHsMetricEquiv q q' 1 n).continuous.comp
      (hodgeOneFormHs q g n).continuous) ((hodgeOneFormHs q' g n).continuous.comp
        (covariantHsMetricEquiv q q' 1 (n + 2)).continuous)) ?_
  intro T
  simp only [ccToHsLin_apply, hodge_core, map_sub, covariantHsMetricEquiv_ccTensorToHs]
  rfl

/-- The complete Hodge operator also commutes with decreasing integer
Sobolev regularity. -/
theorem tensorHsInclusion_hodgeOneFormHs (q g : SmoothRiemannianMetric I M)
    {n m : ℕ} (hnm : n ≤ m) (u : TensorHs q 0 1 ((m + 2 : ℕ) : ℝ)) :
    tensorHsInclusion (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ))
        (hodgeOneFormHs q g m u) =
      hodgeOneFormHs q g n (tensorHsInclusion
        (by exact_mod_cast Nat.add_le_add_right hnm 2 :
          ((n + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ)) u) := by
  let Jout := tensorHsInclusion (g := q) (r := 0) (s := 1)
    (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ))
  let Jin := tensorHsInclusion (g := q) (r := 0) (s := 1)
    (by exact_mod_cast Nat.add_le_add_right hnm 2 :
      ((n + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ))
  refine (ccToHsLin_dense q 1 (by positivity : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ))).induction_on
    u (isClosed_eq (Jout.continuous.comp (hodgeOneFormHs q g m).continuous)
      ((hodgeOneFormHs q g n).continuous.comp Jin.continuous)) ?_
  intro T
  simp only [ccToHsLin_apply, hodge_core, map_sub, tensorHsInclusion_ccTensorToHs]

end RicciFlow.Analysis.Sobolev
