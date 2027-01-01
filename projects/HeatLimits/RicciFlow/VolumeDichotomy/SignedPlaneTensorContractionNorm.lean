/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedPlaneTensorContraction
import DifferentialGeometry.Geometry.Connection.MetricTrace.Iterated
import DifferentialGeometry.Geometry.Metric.Convergence.DerivativeNorm.Product

/-! # Physical covariant jet bounds for covector insertion -/
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Covariant insertion costs one metric trace and the ordinary Leibniz
convolution of the actual physical tensor jets. In particular this controls
second derivatives without any derivatives of a chosen moving frame. -/
theorem signedCovectorInsertion_jet_norm_le (g : SmoothRiemannianMetric I M)
    {s : ℕ} (A : Tensor0SField (I := I) (M := M) ∞ (s + 1))
    (β : Tensor0SField (I := I) (M := M) ∞ 1) (k : ℕ) (x : M) :
    Real.sqrt (normSq0S g x (s + k) (iterCov g s (signedCovectorInsertion g A β) k x)) ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (s + k + 2)) *
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
          Real.sqrt (normSq0S g x (s + 1 + j) (iterCov g (s + 1) A j x)) *
          Real.sqrt (normSq0S g x (1 + (k - j)) (iterCov g 1 β (k - j) x)) := by
  classical
  obtain ⟨basis,hON⟩ := exists_orthonormal_basis (I := I) g x
  have hinv : MetricInverseInBasis g x basis (identityInvMetric) := by
    have h := metricInverseInBasis_of_orthonormal g basis hON
    intro i j
    simpa [identityInvMetric,diagonalInvMetric] using h i j
  have ht := iterCov_metricTrace_normSq_le g
    (Tensor0SField.domDomCongr ∞ (finRotate (s + 2))
      (tensor0SFieldProduct (s := s + 1) (q := 1) ∞ A β)) k x
  rw [normSq0S_iterCov_domDomCongr g (finRotate (s + 2))
    (tensor0SFieldProduct (s := s + 1) (q := 1) ∞ A β) k x basis hinv] at ht
  have hs := Real.sqrt_le_sqrt ht
  rw [Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg _) _)] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left
    (iterCov_product_sqrtNormSq_le g x basis hinv k A β) (Real.sqrt_nonneg _))

end RicciFlow.VolumeDichotomy
