import IndexTheory.Index.SpinCBundleDiracSmooth4
import IndexTheory.Index.SpinorL2Space4
import IndexTheory.SpinCIndex.SmoothResolvent
import DifferentialGeometry.Geometry.Connection.Laplacian.VectorBundle

/-! The SAME original smooth chiral Dirac square and energy resolvent consume
raw local iterates, under the explicit global Weitzenboeck comparison. This
comparison, the original energy core and H1 realization remain Pro inputs.
No desired residual estimate, endpoint or graph equality is assumed. -/
noncomputable section
open Bundle Module.End ContinuousLinearMap MeasureTheory DifferentialGeometry
open IndexTheory.Index.HermitianSectionL2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection
open IndexTheory.Index.Spin4
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ProRawDiracSquareConsumer

private theorem shifted_square_of_two_iterates {E : Type*} [AddCommGroup E] [Module ℂ E]
    (P : E →ₗ[ℂ] E) (s₀ s₁ s₂ : E) (h₀ : P s₀ = -s₁) (h₁ : P s₁ = -s₂) :
    ((P + (LinearMap.id : E →ₗ[ℂ] E))^2) s₀ = s₀ - (2 : ℂ) • s₁ + s₂ := by
  rw [pow_two, Module.End.mul_apply]
  simp only [LinearMap.add_apply, LinearMap.id_apply, map_add, h₀, map_neg, h₁]
  module

variable {Hmodel : Type*} [TopologicalSpace Hmodel]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) Hmodel} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace Hmodel M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
local instance : FiniteDimensional ℝ positiveSpinors := FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors := FiniteDimensional.trans ℝ ℂ negativeSpinors
/-- Under the exact original global-square comparison, two actual smooth
raw iterates give the original complex shifted Dirac-square polynomial. -/
theorem originalPositive_shiftedDiracSquare_of_rawIterates
    (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
    (q : ι → ∀ x : M, IndexTheory.Index.MetricTangentCoframe g x)
    (hmatch : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
    (K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)
    (hSquare : ∀ s : PositiveSmoothL2 C g, ∀ y,
      toSection I (riemannianVolumeMeasure I M g)
        (smoothBundleDiracMinus A g q hmatch R (smoothBundleDiracPlus A g q hmatch R s)) y =
      -(rawBundleConnLap g A.positiveCovariantDerivative (toSection I (riemannianVolumeMeasure I M g) s) y -
        K y (toSection I (riemannianVolumeMeasure I M g) s y)))
    (s₀ s₁ s₂ : PositiveSmoothL2 C g)
    (hs₁ : ∀ y, toSection I (riemannianVolumeMeasure I M g) s₁ y =
      rawBundleConnLap g A.positiveCovariantDerivative (toSection I (riemannianVolumeMeasure I M g) s₀) y -
        K y (toSection I (riemannianVolumeMeasure I M g) s₀ y))
    (hs₂ : ∀ y, toSection I (riemannianVolumeMeasure I M g) s₂ y =
      rawBundleConnLap g A.positiveCovariantDerivative (toSection I (riemannianVolumeMeasure I M g) s₁) y -
        K y (toSection I (riemannianVolumeMeasure I M g) s₁ y))
    :
    let P : PositiveSmoothL2 C g →ₗ[ℂ] PositiveSmoothL2 C g :=
      (show NegativeSmoothL2 C g →ₗ[ℂ] PositiveSmoothL2 C g from smoothBundleDiracMinus A g q hmatch R).comp
      (show PositiveSmoothL2 C g →ₗ[ℂ] NegativeSmoothL2 C g from smoothBundleDiracPlus A g q hmatch R)
    ((P + (LinearMap.id : PositiveSmoothL2 C g →ₗ[ℂ] PositiveSmoothL2 C g))^2) s₀ = s₀ - (2 : ℂ) • s₁ + s₂ := by
  apply shifted_square_of_two_iterates
  · apply ContMDiffSection.ext
    intro y
    change toSection I (riemannianVolumeMeasure I M g)
      (smoothBundleDiracMinus A g q hmatch R (smoothBundleDiracPlus A g q hmatch R s₀)) y =
        -toSection I (riemannianVolumeMeasure I M g) s₁ y
    rw [hSquare, hs₁]
  · apply ContMDiffSection.ext
    intro y
    change toSection I (riemannianVolumeMeasure I M g)
      (smoothBundleDiracMinus A g q hmatch R (smoothBundleDiracPlus A g q hmatch R s₁)) y =
        -toSection I (riemannianVolumeMeasure I M g) s₂ y
    rw [hSquare, hs₂]

#check @originalPositive_shiftedDiracSquare_of_rawIterates
#print axioms originalPositive_shiftedDiracSquare_of_rawIterates

/-- The SAME original energy resolvent squared maps the actual raw graph
polynomial to the original smooth input. This is derived from Green/core
coercivity and the original square comparison, not supplied as a graph axiom. -/
theorem originalPositive_resolventSquared_rawIterates
    (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
    (q : ι → ∀ x : M, IndexTheory.Index.MetricTangentCoframe g x)
    (hmatch : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
    (K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)
    (hSquare : ∀ s : PositiveSmoothL2 C g, ∀ y,
      toSection I (riemannianVolumeMeasure I M g)
        (smoothBundleDiracMinus A g q hmatch R (smoothBundleDiracPlus A g q hmatch R s)) y =
      -(rawBundleConnLap g A.positiveCovariantDerivative (toSection I (riemannianVolumeMeasure I M g) s) y -
        K y (toSection I (riemannianVolumeMeasure I M g) s y)))
    (s₀ s₁ s₂ : PositiveSmoothL2 C g)
    (hs₁ : ∀ y, toSection I (riemannianVolumeMeasure I M g) s₁ y =
      rawBundleConnLap g A.positiveCovariantDerivative (toSection I (riemannianVolumeMeasure I M g) s₀) y -
        K y (toSection I (riemannianVolumeMeasure I M g) s₀ y))
    (hs₂ : ∀ y, toSection I (riemannianVolumeMeasure I M g) s₂ y =
      rawBundleConnLap g A.positiveCovariantDerivative (toSection I (riemannianVolumeMeasure I M g) s₁) y -
        K y (toSection I (riemannianVolumeMeasure I M g) s₁ y))
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (inc : V →L[ℂ] PositiveL2Space C g) (D : V →L[ℂ] NegativeL2Space C g)
    (core : SmoothEnergyCore (E := PositiveSmoothL2 C g) (E' := NegativeSmoothL2 C g)
      inc D
      (show PositiveSmoothL2 C g →ₗ[ℂ] NegativeSmoothL2 C g from smoothBundleDiracPlus A g q hmatch R)
      (show NegativeSmoothL2 C g →ₗ[ℂ] PositiveSmoothL2 C g from smoothBundleDiracMinus A g q hmatch R))
    (hsource : core.sourceEmbedding = positiveSmoothEmbedding C g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖^2 ≤ ‖inc v‖^2 + ‖D v‖^2) :
    (energyResolvent inc D h ^ 2)
      (positiveSmoothEmbedding C g (s₀ - (2 : ℂ) • s₁ + s₂)) =
        positiveSmoothEmbedding C g s₀ := by
  have he := originalPositive_shiftedDiracSquare_of_rawIterates A g q hmatch R K hSquare s₀ s₁ s₂ hs₁ hs₂
  have hr := core.energyResolvent_pow_shifted_smooth h 2 s₀
  rw [hsource, he] at hr
  exact hr

#check @originalPositive_resolventSquared_rawIterates
#print axioms originalPositive_resolventSquared_rawIterates

/-- Under the exact original global-square comparison, two actual smooth
raw iterates give the original complex shifted Dirac-square polynomial. -/
theorem originalNegative_shiftedDiracSquare_of_rawIterates
    (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
    (q : ι → ∀ x : M, IndexTheory.Index.MetricTangentCoframe g x)
    (hmatch : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
    (K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)
    (hSquare : ∀ s : NegativeSmoothL2 C g, ∀ y,
      toSection I (riemannianVolumeMeasure I M g)
        (smoothBundleDiracPlus A g q hmatch R (smoothBundleDiracMinus A g q hmatch R s)) y =
      -(rawBundleConnLap g A.negativeCovariantDerivative (toSection I (riemannianVolumeMeasure I M g) s) y -
        K y (toSection I (riemannianVolumeMeasure I M g) s y)))
    (s₀ s₁ s₂ : NegativeSmoothL2 C g)
    (hs₁ : ∀ y, toSection I (riemannianVolumeMeasure I M g) s₁ y =
      rawBundleConnLap g A.negativeCovariantDerivative (toSection I (riemannianVolumeMeasure I M g) s₀) y -
        K y (toSection I (riemannianVolumeMeasure I M g) s₀ y))
    (hs₂ : ∀ y, toSection I (riemannianVolumeMeasure I M g) s₂ y =
      rawBundleConnLap g A.negativeCovariantDerivative (toSection I (riemannianVolumeMeasure I M g) s₁) y -
        K y (toSection I (riemannianVolumeMeasure I M g) s₁ y))
    :
    let P : NegativeSmoothL2 C g →ₗ[ℂ] NegativeSmoothL2 C g :=
      (show PositiveSmoothL2 C g →ₗ[ℂ] NegativeSmoothL2 C g from smoothBundleDiracPlus A g q hmatch R).comp
      (show NegativeSmoothL2 C g →ₗ[ℂ] PositiveSmoothL2 C g from smoothBundleDiracMinus A g q hmatch R)
    ((P + (LinearMap.id : NegativeSmoothL2 C g →ₗ[ℂ] NegativeSmoothL2 C g))^2) s₀ = s₀ - (2 : ℂ) • s₁ + s₂ := by
  apply shifted_square_of_two_iterates
  · apply ContMDiffSection.ext
    intro y
    change toSection I (riemannianVolumeMeasure I M g)
      (smoothBundleDiracPlus A g q hmatch R (smoothBundleDiracMinus A g q hmatch R s₀)) y =
        -toSection I (riemannianVolumeMeasure I M g) s₁ y
    rw [hSquare, hs₁]
  · apply ContMDiffSection.ext
    intro y
    change toSection I (riemannianVolumeMeasure I M g)
      (smoothBundleDiracPlus A g q hmatch R (smoothBundleDiracMinus A g q hmatch R s₁)) y =
        -toSection I (riemannianVolumeMeasure I M g) s₂ y
    rw [hSquare, hs₂]

#check @originalNegative_shiftedDiracSquare_of_rawIterates
#print axioms originalNegative_shiftedDiracSquare_of_rawIterates

/-- The SAME original energy resolvent squared maps the actual raw graph
polynomial to the original smooth input. This is derived from Green/core
coercivity and the original square comparison, not supplied as a graph axiom. -/
theorem originalNegative_resolventSquared_rawIterates
    (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
    (q : ι → ∀ x : M, IndexTheory.Index.MetricTangentCoframe g x)
    (hmatch : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
    (K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)
    (hSquare : ∀ s : NegativeSmoothL2 C g, ∀ y,
      toSection I (riemannianVolumeMeasure I M g)
        (smoothBundleDiracPlus A g q hmatch R (smoothBundleDiracMinus A g q hmatch R s)) y =
      -(rawBundleConnLap g A.negativeCovariantDerivative (toSection I (riemannianVolumeMeasure I M g) s) y -
        K y (toSection I (riemannianVolumeMeasure I M g) s y)))
    (s₀ s₁ s₂ : NegativeSmoothL2 C g)
    (hs₁ : ∀ y, toSection I (riemannianVolumeMeasure I M g) s₁ y =
      rawBundleConnLap g A.negativeCovariantDerivative (toSection I (riemannianVolumeMeasure I M g) s₀) y -
        K y (toSection I (riemannianVolumeMeasure I M g) s₀ y))
    (hs₂ : ∀ y, toSection I (riemannianVolumeMeasure I M g) s₂ y =
      rawBundleConnLap g A.negativeCovariantDerivative (toSection I (riemannianVolumeMeasure I M g) s₁) y -
        K y (toSection I (riemannianVolumeMeasure I M g) s₁ y))
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (inc : V →L[ℂ] NegativeL2Space C g) (D : V →L[ℂ] PositiveL2Space C g)
    (core : SmoothEnergyCore (E := NegativeSmoothL2 C g) (E' := PositiveSmoothL2 C g)
      inc D
      (show NegativeSmoothL2 C g →ₗ[ℂ] PositiveSmoothL2 C g from smoothBundleDiracMinus A g q hmatch R)
      (show PositiveSmoothL2 C g →ₗ[ℂ] NegativeSmoothL2 C g from smoothBundleDiracPlus A g q hmatch R))
    (hsource : core.sourceEmbedding = negativeSmoothEmbedding C g)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ v, c * ‖v‖^2 ≤ ‖inc v‖^2 + ‖D v‖^2) :
    (energyResolvent inc D h ^ 2)
      (negativeSmoothEmbedding C g (s₀ - (2 : ℂ) • s₁ + s₂)) =
        negativeSmoothEmbedding C g s₀ := by
  have he := originalNegative_shiftedDiracSquare_of_rawIterates A g q hmatch R K hSquare s₀ s₁ s₂ hs₁ hs₂
  have hr := core.energyResolvent_pow_shifted_smooth h 2 s₀
  rw [hsource, he] at hr
  exact hr

#check @originalNegative_resolventSquared_rawIterates
#print axioms originalNegative_resolventSquared_rawIterates

end IndexTheory.SpinCIndex.ProRawDiracSquareConsumer
