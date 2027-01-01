import IndexTheory.Index.PerturbedSpinorEnergy4
import SpinCIndex.evidence.ProConnectionLaplacianNormalizationConsumer

/-! Consume the published Pro intrinsic positive Weitzenbock theorem in the
raw connection-Laplacian convention of the Air heat argument. Owner geometry
is imported unchanged. The complex potential-field comparison is explicit;
this adapter does not construct a smooth potential or the negative square. -/

noncomputable section
open Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.Index.Spin4.VariationWeitzenbock4
open IndexTheory.Index.HermitianSectionL2
open IndexTheory.SpinCIndex.ProConnectionLaplacianNormalizationConsumer
open scoped Manifold ContDiff Topology

namespace IndexTheory.SpinCIndex.ProPublishedPositiveSquareConsumer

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

/-- The genuine positive smooth Dirac square has Air's raw-Laplacian sign
and the exact published scalar-plus-determinant-curvature potential. -/
theorem actualPositiveSmoothSquare_raw
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) (x : M) :
    smoothBundleDiracMinus A g q hm Rframe (smoothBundleDiracPlus A g q hm Rframe s) x =
      -(rawBundleConnLap g (A).positiveCovariantDerivative s x -
        PerturbedSpinorEnergy4.potential g q hm hq β x (s x)) := by
  change bundleDiracMinus A g q (bundleDiracPlus A g q s) x = _
  rw [PerturbedSpinorEnergy4.perturbed_square_eq_laplacian_add_potential g q hm hq β s x,
    positiveConnectionLaplacian_eq_neg_raw A g q Rframe]
  abel

variable [CompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Discharge the precise positive smooth-L2 square premise of the heat
consumer from a pointwise comparison with the published original potential.
No smoothness or full chiral algebra match is inferred from this comparison. -/
theorem actualPositiveL2Square_raw_of_potential
    (K : ∀ x, C.positiveCore.Fiber x →L[ℂ] C.positiveCore.Fiber x)
    (hpotential : ∀ x v, K x v = PerturbedSpinorEnergy4.potential g q hm hq β x v) :
    ∀ s : PositiveSmoothL2 C g, ∀ x,
      toSection I (riemannianVolumeMeasure I M g)
        (smoothBundleDiracMinus A g q hm Rframe (smoothBundleDiracPlus A g q hm Rframe s)) x =
      -(rawBundleConnLap g (A).positiveCovariantDerivative
        (toSection I (riemannianVolumeMeasure I M g) s) x -
        K x (toSection I (riemannianVolumeMeasure I M g) s x)) := by
  intro s x
  have h := actualPositiveSmoothSquare_raw g q hm hq β
    (toSection I (riemannianVolumeMeasure I M g) s) x
  rw [← hpotential] at h
  exact h

#check @actualPositiveSmoothSquare_raw
#print axioms actualPositiveSmoothSquare_raw
#check @actualPositiveL2Square_raw_of_potential
#print axioms actualPositiveL2Square_raw_of_potential

end IndexTheory.SpinCIndex.ProPublishedPositiveSquareConsumer
