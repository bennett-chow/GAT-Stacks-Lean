import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorEigenvalues
import DifferentialGeometry.Geometry.Curvature.DimensionThree.CurvatureOperatorRankReduction
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared
import Mathlib.Tactic

/-! Pointwise rank-one curvature spectra for Appendix B.

The pinned ordered sectional eigenvalues are descending, and its trace-normalized
matrix has twice the sectional eigenvalues. Pointwise rank alone gives the
intrinsic Ricci norm identity, but gives no vanishing derivative jets. The final
high-power margin therefore retains an explicit Laplacian hypothesis.
-/

noncomputable section
open DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold I 3 M := IsManifold.of_le (n := ∞) (by decide)

/-- Sectional eigenvalues divided by the actual scalar curvature, in the
pinned descending order. -/
def normalizedSectionalSpectrum (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I x)) (i : Fin 3) : ℝ :=
  orderedSectionalCurvaturesAt x basis (metricAlgebraicCurvatureTensorAt g x) i /
    metricScalarAt g x

theorem normalizedSectionalSpectrum_of_rank_one
    (g : SmoothRiemannianMetric I M) (x : M)
    (basis : Module.Basis (Fin 3) ℝ (TangentSpace I x))
    (horth : OrthonormalBasisAt g x basis)
    (hcone : metricAlgebraicCurvatureTensorAt g x ∈ algebraicCurvatureOperatorNonnegativeCone)
    (hrank : Module.finrank ℝ (curvatureOperatorImageAt g x
      (metricAlgebraicCurvatureTensorAt g x)) = 1)
    (hS : 0 < metricScalarAt g x) :
    normalizedSectionalSpectrum g x basis = ![1/2, 0, 0] := by
  let A := metricAlgebraicCurvatureTensorAt g x
  let B := traceNormalizedCurvatureOperatorMatrixAt x basis A
  let hB := traceNormalizedCurvatureOperatorMatrixAt_isHermitian x basis A
  obtain ⟨hpos, h1, h2⟩ :=
    traceNormalizedCurvatureOperatorMatrixAt_eigenvalues_of_image_finrank_eq_one
      g x basis horth A hcone hrank
  have htrace : B.trace = metricScalarAt g x :=
    traceNormalizedMetricCurvatureOperatorMatrixAt_trace_eq_metricScalarAt g x basis horth
  have hsum : B.trace = ∑ i : Fin (Fintype.card (Fin 3)), hB.eigenvalues₀ i := by
    rw [Matrix.IsHermitian.trace_eq_sum_eigenvalues hB]
    simpa using!
      DifferentialGeometry.Analysis.Convex.sum_eigenvalues_eq_sum_eigenvalues₀ B hB
  change hB.eigenvalues₀ 1 = 0 at h1
  change hB.eigenvalues₀ 2 = 0 at h2
  have hsum0 : (∑ i : Fin (Fintype.card (Fin 3)), hB.eigenvalues₀ i) =
      hB.eigenvalues₀ 0 := by
    apply Finset.sum_eq_single 0
    · intro i _ hi
      fin_cases i
      · exact False.elim (hi rfl)
      · exact h1
      · exact h2
    · simp
  have h0 : hB.eigenvalues₀ 0 = metricScalarAt g x :=
    hsum0.symm.trans (hsum.symm.trans htrace)
  have heig := traceNormalizedCurvatureOperatorMatrixAt_eigenvalues x basis A
  have he0 := congrFun heig 0
  have he1 := congrFun heig 1
  have he2 := congrFun heig 2
  change hB.eigenvalues₀ 0 = 2 * orderedSectionalCurvaturesAt x basis A 0 at he0
  change hB.eigenvalues₀ 1 = 2 * orderedSectionalCurvaturesAt x basis A 1 at he1
  change hB.eigenvalues₀ 2 = 2 * orderedSectionalCurvaturesAt x basis A 2 at he2
  change hB.eigenvalues₀ 1 = 0 at h1
  change hB.eigenvalues₀ 2 = 0 at h2
  funext i
  fin_cases i
  · change orderedSectionalCurvaturesAt x basis A 0 / metricScalarAt g x = 1/2
    apply (div_eq_iff hS.ne').2
    linarith
  · change orderedSectionalCurvaturesAt x basis A 1 / metricScalarAt g x = 0
    have hz : orderedSectionalCurvaturesAt x basis A 1 = 0 := by linarith
    rw [hz, zero_div]
  · change orderedSectionalCurvaturesAt x basis A 2 / metricScalarAt g x = 0
    have hz : orderedSectionalCurvaturesAt x basis A 2 = 0 := by linarith
    rw [hz, zero_div]

theorem curvatureDefect_eq_zero_of_rank_one
    (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) = 3)
    (hrank : Module.finrank ℝ (curvatureOperatorImageAt g x
      (metricAlgebraicCurvatureTensorAt g x)) = 1) :
    2 * Tensor0SBundle.normSq0S g x 2 (metricRicciAt g x) - (metricScalarAt g x)^2 = 0 := by
  have hr : metricCurvatureOperatorRankAt g x hdim = 1 := by
    rwa [metricCurvatureOperatorRankAt_eq_curvatureOperatorImageAt_finrank]
  exact sub_eq_zero.mpr
    (two_mul_normSq0S_metricRicciAt_eq_metricScalarAt_sq_of_metricCurvatureOperatorRankAt_eq_one
      g x hdim hr)

omit [T2Space M] in
/-- The normalized gradient defect vanishes only with an explicit first-jet
hypothesis; it is not a consequence of pointwise rank one. -/
theorem scalarGradientRatio_eq_zero_of_gradient_eq_zero
    (g : SmoothRiemannianMetric I M) (x : M)
    (hgrad : gradFun g (fun y => metricScalarAt g y) x = 0) :
    normGradSqFun g (fun y => metricScalarAt g y) x / (metricScalarAt g x)^3 = 0 := by
  simp only [normGradSqFun_def, hgrad, map_zero, zero_div]

/-- The high-power H margin of the manuscript, with the second-jet hypothesis
made explicit. The rank identity supplies the Ricci term; H is not zero. -/
theorem highPowerH_margin_of_rank_one_and_laplacian_zero
    (g : SmoothRiemannianMetric I M) (x : M)
    (hdim : Module.finrank ℝ (TangentSpace I x) = 3)
    (hrank : Module.finrank ℝ (curvatureOperatorImageAt g x
      (metricAlgebraicCurvatureTensorAt g x)) = 1)
    (T : ℝ) (hS4 : 4 ≤ metricScalarAt g x) (hT : 4 ≤ T)
    (hLap : laplacian (LeviCivita g) g (fun y => metricScalarAt g y) x = 0) :
    (3/8 : ℝ) ≤ ((2-2/T)*laplacian (LeviCivita g) g
      (fun y => metricScalarAt g y) x + (1-2/T)*
      (2*Tensor0SBundle.normSq0S g x 2 (metricRicciAt g x)-metricScalarAt g x)) /
        (metricScalarAt g x)^2 := by
  let S := metricScalarAt g x
  change 4 ≤ S at hS4
  rw [hLap]
  change (3/8 : ℝ) ≤ ((2-2/T)*0 + (1-2/T)*
      (2*Tensor0SBundle.normSq0S g x 2 (metricRicciAt g x)-S)) / S^2
  have hD := curvatureDefect_eq_zero_of_rank_one g x hdim hrank
  change 2 * Tensor0SBundle.normSq0S g x 2 (metricRicciAt g x) - S^2 = 0 at hD
  have hspos : 0 < S := by linarith
  have htpos : 0 < T := by linarith
  have hrecS : 1/S ≤ 1/4 := (div_le_div_iff₀ hspos (by norm_num)).2 (by linarith)
  have hrecT : 2/T ≤ 1/2 := (div_le_div_iff₀ htpos (by norm_num)).2 (by linarith)
  have heq : ((2-2/T)*0 + (1-2/T)*
      (2*Tensor0SBundle.normSq0S g x 2 (metricRicciAt g x)-S)) / S^2 =
      (1-2/T)*(1-1/S) := by
    field_simp
    nlinarith
  rw [heq]
  nlinarith [mul_nonneg (show 0 ≤ (1-2/T)-1/2 by linarith)
    (show 0 ≤ (1-1/S)-3/4 by linarith)]

end RicciFlow.VolumeDichotomy
