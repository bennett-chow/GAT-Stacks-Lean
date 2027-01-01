/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.CovariantMetricEquiv
import RicciFlow.Analysis.Sobolev.HodgeInclusion
import DifferentialGeometry.Tensor.RSTensor.Field

/-! A connection heat operator with an arbitrary smooth bundle potential.
The spatial metric and the Sobolev reference metric are independent.
The potential is an actual smooth endomorphism field, with no flow equation. -/

noncomputable section
open Set Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Integral.L2 DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open RicciFlow.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Sobolev

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

/-- The entire lower-order part of the geometric rough Laplacian plus
a smooth covariant-tensor endomorphism potential. -/
def covariantHeatLowerOrderHs (q g : SmoothRiemannianMetric I M) (s n : ℕ)
    (V : TensorRSField (I := I) (M := M) ∞ s s) :
    TensorHs q 0 s ((n : ℝ) + 1) →L[ℝ] TensorHs q 0 s (n : ℝ) :=
  covariantLowerOrderHs q g s n +
    (appHs q s s n ⟨V, HasCompactSupport.of_compactSpace _⟩).comp
      (tensorHsInclusion (by linarith : (n : ℝ) ≤ (n : ℝ) + 1))

/-- The actual connection heat operator Delta_g^nabla + V on the fixed
integer Sobolev scale of q. The potential is an intrinsic smooth field. -/
def covariantHeatHs (q g : SmoothRiemannianMetric I M) (s n : ℕ)
    (V : TensorRSField (I := I) (M := M) ∞ s s) :
    TensorHs q 0 s ((n + 2 : ℕ) : ℝ) →L[ℝ] TensorHs q 0 s (n : ℝ) :=
  (covariantRoughLaplacianHs q g s n).comp
      (tensorHsInclusion (by norm_num : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ))) +
    (appHs q s s n ⟨V, HasCompactSupport.of_compactSpace _⟩).comp
      (tensorHsInclusion (by exact_mod_cast Nat.le_add_right n 2 :
        (n : ℝ) ≤ ((n + 2 : ℕ) : ℝ)))

/-- Principal and lower-order decomposition of the same geometric operator. -/
theorem covariantHeatHs_eq_principal_add_lower (q g : SmoothRiemannianMetric I M)
    (s n : ℕ) (V : TensorRSField (I := I) (M := M) ∞ s s)
    (u : TensorHs q 0 s ((n + 2 : ℕ) : ℝ)) :
    covariantHeatHs q g s n V u =
      covariantPrincipalPartHs q g s n
          (tensorHsInclusion (by norm_num : (n : ℝ) + 2 ≤ ((n + 2 : ℕ) : ℝ)) u) +
        covariantHeatLowerOrderHs q g s n V
          (tensorHsInclusion (by norm_num : (n : ℝ) + 1 ≤ ((n + 2 : ℕ) : ℝ)) u) := by
  simp only [covariantHeatHs, covariantRoughLaplacianHs, covariantHeatLowerOrderHs,
    _root_.add_apply, ContinuousLinearMap.comp_apply]
  abel

/-- On the dense smooth core, the operator is the actual geometric
rough Laplacian plus the actual fiberwise potential. -/
theorem covariantHeatHs_ccTensorToHs (q g : SmoothRiemannianMetric I M)
    (s n : ℕ) (V : TensorRSField (I := I) (M := M) ∞ s s)
    (T : SmoothCcTensor q 0 s) :
    covariantHeatHs q g s n V (ccTensorToHs q s ((n + 2 : ℕ) : ℝ) T) =
      ccTensorToHs q s (n : ℝ) (tensorCoreMetricEquiv g q 0 s
        (rawTensorConnLapSmooth g 0 s (tensorCoreMetricEquiv q g 0 s T))) +
      ccTensorToHs q s (n : ℝ)
        (operatorFieldApply q s s ⟨V, HasCompactSupport.of_compactSpace _⟩ T) := by
  simp only [covariantHeatHs, _root_.add_apply, ContinuousLinearMap.comp_apply,
    tensorHsInclusion_ccTensorToHs, covariantRoughLaplacianHs_apply_ccTensorToHs,
    appHs_apply_ccTensorToHs]

/-- The full geometric operator commutes with canonical change of
Sobolev reference metric, leaving the spatial metric and potential intact. -/
theorem covariantHsMetricEquiv_covariantHeatHs (q q' g : SmoothRiemannianMetric I M)
    (s n : ℕ) (V : TensorRSField (I := I) (M := M) ∞ s s)
    (u : TensorHs q 0 s ((n + 2 : ℕ) : ℝ)) :
    covariantHsMetricEquiv q q' s n (covariantHeatHs q g s n V u) =
      covariantHeatHs q' g s n V (covariantHsMetricEquiv q q' s (n + 2) u) := by
  refine (ccToHsLin_dense q s (by positivity : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ))).induction_on
    u (isClosed_eq ((covariantHsMetricEquiv q q' s n).continuous.comp
      (covariantHeatHs q g s n V).continuous) ((covariantHeatHs q' g s n V).continuous.comp
        (covariantHsMetricEquiv q q' s (n + 2)).continuous)) ?_
  intro T
  simp only [ccToHsLin_apply, covariantHeatHs_ccTensorToHs, map_add,
    covariantHsMetricEquiv_ccTensorToHs]
  rfl

/-- Decreasing Sobolev order preserves the same geometric connection
heat operator and its potential. -/
theorem tensorHsInclusion_covariantHeatHs (q g : SmoothRiemannianMetric I M)
    (s : ℕ) {n m : ℕ} (hnm : n ≤ m) (V : TensorRSField (I := I) (M := M) ∞ s s)
    (u : TensorHs q 0 s ((m + 2 : ℕ) : ℝ)) :
    tensorHsInclusion (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ))
        (covariantHeatHs q g s m V u) =
      covariantHeatHs q g s n V (tensorHsInclusion
        (by exact_mod_cast Nat.add_le_add_right hnm 2 :
          ((n + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ)) u) := by
  let Jout := tensorHsInclusion (g := q) (r := 0) (s := s)
    (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ))
  let Jin := tensorHsInclusion (g := q) (r := 0) (s := s)
    (by exact_mod_cast Nat.add_le_add_right hnm 2 :
      ((n + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ))
  refine (ccToHsLin_dense q s (by positivity : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ))).induction_on
    u (isClosed_eq (Jout.continuous.comp (covariantHeatHs q g s m V).continuous)
      ((covariantHeatHs q g s n V).continuous.comp Jin.continuous)) ?_
  intro T
  simp only [ccToHsLin_apply, covariantHeatHs_ccTensorToHs, map_add,
    tensorHsInclusion_ccTensorToHs]

end RicciFlow.Analysis.Sobolev
