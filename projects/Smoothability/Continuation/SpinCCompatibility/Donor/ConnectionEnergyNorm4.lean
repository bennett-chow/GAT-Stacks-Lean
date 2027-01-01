import Continuation.SpinCCompatibility.Donor.ConnectionEnergy4
import Continuation.SpinCCompatibility.Donor.SpinorL2Space4

/-! Literal donor connection energy norms; compactness is not a hidden estimate. -/
noncomputable section
namespace IndexTheory.Index.Spin4.ConnectionH1Comparison4
open Bundle DifferentialGeometry
open scoped Manifold ContDiff

section ActualEnergy
open MeasureTheory DifferentialGeometry.Integral.Measure ConnectionEnergy4
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℂ (V x)]
  [∀ x, NormedSpace ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  (D : CovariantDerivative I F V) (g : SmoothRiemannianMetric I M)

/-- The actual positive metric contraction, with its intrinsic square root. -/
def connectionGradientNorm (s : ∀ y, V y) (x : M) : ℝ :=
  Real.sqrt (covariantEnergy D g s s x).re

omit [∀ x, IsScalarTower ℝ ℂ (V x)] in
theorem connectionGradientNorm_nonneg (s : ∀ y, V y) (x : M) :
    0 ≤ connectionGradientNorm D g s x := Real.sqrt_nonneg _

theorem connectionGradientNorm_coframe (s : ∀ y, V y) (x : M)
    (q : MetricTangentCoframe g x) :
    connectionGradientNorm D g s x = Real.sqrt (∑ r : Fin 4,
      ‖D s x ((q.toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))‖ ^ 2) := by
  rw [connectionGradientNorm, covariantEnergy_coframe D g s s x q]
  congr 1
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl (fun _ _ => inner_self_eq_norm_sq (𝕜 := ℂ) _)

theorem covariantEnergy_self_re_nonneg (s : ∀ y, V y) (x : M) :
    0 ≤ (covariantEnergy D g s s x).re := by
  rw [covariantEnergy_coframe D g s s x (defaultMetricTangentCoframe g x)]
  rw [Complex.re_sum]
  exact Finset.sum_nonneg (fun _ _ => inner_self_nonneg (𝕜 := ℂ))


variable [T2Space M] [CompactSpace M]
private local instance energyNormBorel : MeasurableSpace M := borel M
private local instance energyNormBorelSpace : BorelSpace M := ⟨rfl⟩

/-- The real energy seminorm uses the existing unaveraged covariant contraction. -/
def connectionEnergyNorm (s : ∀ y, V y) : ℝ :=
  Real.sqrt (∫ x, (covariantEnergy D g s s x).re ∂riemannianVolumeMeasure I M g)

omit [∀ x, IsScalarTower ℝ ℂ (V x)] in
theorem connectionEnergyNorm_nonneg (s : ∀ y, V y) :
    0 ≤ connectionEnergyNorm D g s := Real.sqrt_nonneg _

theorem connectionEnergyNorm_sq (s : ∀ y, V y) :
    connectionEnergyNorm D g s ^ 2 =
      ∫ x, (covariantEnergy D g s s x).re ∂riemannianVolumeMeasure I M g := by
  exact Real.sq_sqrt (integral_nonneg (covariantEnergy_self_re_nonneg D g s))

end ActualEnergy
end IndexTheory.Index.Spin4.ConnectionH1Comparison4
end
