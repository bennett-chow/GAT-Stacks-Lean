import SpinCIndex.evidence.ProPublishedPositiveSquareConsumer

/-! Consume the already published opposite-chirality square and intrinsic
determinant-curvature coordinates. This is an Air convention adapter; the
underlying Weitzenbock calculation and curvature producers remain Pro's. -/

noncomputable section
open Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.Index.Spin4.VariationWeitzenbock4
open IndexTheory.Index.Spin4.IntrinsicCurvatureAction4
open IndexTheory.Index.Spin4.BundleConnectionLaplacian4
open IndexTheory.Index.DeterminantCurvatureVariation4
open IndexTheory.Index.HermitianSectionL2
open IndexTheory.SpinCIndex.ProConnectionLaplacianNormalizationConsumer
open scoped Manifold ContDiff Topology

namespace IndexTheory.SpinCIndex.ProPublishedNegativeSquareConsumer

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ k, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q k y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet k))
  (β : SmoothRealOneForm (I := I) (M := M))

local notation "A" => perturbedGeometricForms g q hm hq β
local notation "Rframe" => perturbedGeometricForms_regularity g q hm hq β

/-- The original negative square, with its published scalar one-quarter and
determinant half-curvature terms, in the Air raw-Laplacian convention. -/
theorem actualNegativeSmoothSquare_raw
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) (x : M) :
    smoothBundleDiracPlus A g q hm Rframe (smoothBundleDiracMinus A g q hm Rframe s) x =
      -(rawBundleConnLap g (A).negativeCovariantDerivative s x -
        (((metricScalarAt g x : ℂ) / 4) • s x +
          (1 / 2 : ℂ) • metricTwoFormMinus g q x (curvatureForm g q hm hq β x) (s x))) := by
  have h := perturbedDiracPlusMinus_weitzenbock g q hm hq β s x
  have ht (v : C.negativeCore.Fiber x) :
      (C.negativeCore.localTriv (C.indexAt x) ⟨x, v⟩).2 = v :=
    C.negativeCore.coordChange_self (C.indexAt x) x (C.mem_baseSet_at x) v
  have hs : coreChartCoordinates C.negativeRealCore (C.indexAt x) s x = s x := ht (s x)
  dsimp only at h
  simp only [ht, hs, PerturbedSpinorEnergy4.curvature_coordinates_center g q hm hq β x] at h
  have hi : bundleDiracPlus A g q (bundleDiracMinus A g q s) x =
      negativeConnectionLaplacian A g s x + ((metricScalarAt g x : ℂ) / 4) • s x +
        (1 / 2 : ℂ) • metricTwoFormMinus g q x (curvatureForm g q hm hq β x) (s x) := by
    apply Subtype.ext
    exact h
  change bundleDiracPlus A g q (bundleDiracMinus A g q s) x = _
  rw [hi, negativeConnectionLaplacian_eq_neg_raw A g q Rframe]
  abel

variable [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The exact negative smooth-L2 square contract follows from the published
opposite square and a pointwise potential comparison. Smoothness of the Hom
field is a separate input to the heat argument, not a consequence asserted here. -/
theorem actualNegativeL2Square_raw_of_potential
    (K : ∀ x, C.negativeCore.Fiber x →L[ℂ] C.negativeCore.Fiber x)
    (hpotential : ∀ x v, K x v = ((metricScalarAt g x : ℂ) / 4) • v +
      (1 / 2 : ℂ) • metricTwoFormMinus g q x (curvatureForm g q hm hq β x) v) :
    ∀ s : NegativeSmoothL2 C g, ∀ x,
      toSection I (riemannianVolumeMeasure I M g)
        (smoothBundleDiracPlus A g q hm Rframe (smoothBundleDiracMinus A g q hm Rframe s)) x =
      -(rawBundleConnLap g (A).negativeCovariantDerivative
        (toSection I (riemannianVolumeMeasure I M g) s) x -
        K x (toSection I (riemannianVolumeMeasure I M g) s x)) := by
  intro s x
  have h := actualNegativeSmoothSquare_raw g q hm hq β
    (toSection I (riemannianVolumeMeasure I M g) s) x
  rw [← hpotential] at h
  exact h

#check @actualNegativeSmoothSquare_raw
#print axioms actualNegativeSmoothSquare_raw
#check @actualNegativeL2Square_raw_of_potential
#print axioms actualNegativeL2Square_raw_of_potential

end IndexTheory.SpinCIndex.ProPublishedNegativeSquareConsumer
