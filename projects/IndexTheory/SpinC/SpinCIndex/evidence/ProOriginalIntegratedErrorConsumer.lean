import IndexTheory.Index.SpinorL2Space4
import SpinCIndex.evidence.ProDiagonalPolynomialFieldConsumer

/-! Integrate the actual difference of original chiral kernels and one
fixed diagonal polynomial, deriving scalar remainder measurability and keeping
the original complex ranks 2+2 and original finite volume. -/

noncomputable section
open MeasureTheory Set DifferentialGeometry Filter
open DifferentialGeometry.Integral.Measure
open IndexTheory.Index.Spin4
open scoped Manifold ContDiff Topology

open IndexTheory.SpinCIndex.ProDiagonalPolynomialFieldConsumer
namespace IndexTheory.SpinCIndex.ProOriginalIntegratedErrorConsumer

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}

local instance : MeasurableSpace M := borel M
local instance : BorelSpace M := ⟨rfl⟩
local instance : ∀ x, FiniteDimensional ℂ (C.positiveCore.Fiber x) :=
  fun x => VectorBundle.finiteDimensional ℂ positiveSpinors C.positiveCore.Fiber x
local instance : ∀ x, FiniteDimensional ℂ (C.negativeCore.Fiber x) :=
  fun x => VectorBundle.finiteDimensional ℂ negativeSpinors C.negativeCore.Fiber x

/-- For the SAME original kernel and fixed coefficient fields, a common
uniform diagonal operator bound and their scalar trace regularity imply an
integrable error, the rank-four quantitative integral bound, and vanishing as
t→0+. No pointwise limit is exchanged with integration. Primary heat consumers
derive all the displayed intermediate inputs from the original geometry. -/
theorem original_diagonal_error_integrable_bound_and_limit
    (g : SmoothRiemannianMetric I M)
    (Hp : ℝ → ∀ x, C.positiveCore.Fiber x →L[ℂ] C.positiveCore.Fiber x)
    (Hn : ℝ → ∀ x, C.negativeCore.Fiber x →L[ℂ] C.negativeCore.Fiber x)
    (Up : ℕ → ∀ x, C.positiveCore.Fiber x →L[ℂ] C.positiveCore.Fiber x)
    (Un : ℕ → ∀ x, C.negativeCore.Fiber x →L[ℂ] C.negativeCore.Fiber x)
    (B : ℝ)
    (hbound : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x,
      ‖Hp t x - diagonalHeatPolynomial4 Up 2 t x‖ ≤ B * t ∧
      ‖Hn t x - diagonalHeatPolynomial4 Un 2 t x‖ ≤ B * t)
    (hheat : ∀ t : ℝ, 0 < t →
      Integrable (fiberSupertrace (Hp t) (Hn t)) (riemannianVolumeMeasure I M g))
    (hpoly : ∀ t : ℝ, Measurable (fiberSupertrace
      (diagonalHeatPolynomial4 Up 2 t) (diagonalHeatPolynomial4 Un 2 t))) :
    (∀ t : ℝ, 0 < t → t ≤ 1 →
      Integrable (fiberSupertrace (Hp t - diagonalHeatPolynomial4 Up 2 t)
        (Hn t - diagonalHeatPolynomial4 Un 2 t)) (riemannianVolumeMeasure I M g) ∧
      |∫ x, fiberSupertrace (Hp t - diagonalHeatPolynomial4 Up 2 t)
        (Hn t - diagonalHeatPolynomial4 Un 2 t) x ∂riemannianVolumeMeasure I M g| ≤
        4 * (B * t) * (riemannianVolumeMeasure I M g).real univ) ∧
    Tendsto (fun t : ℝ => ∫ x, fiberSupertrace
      (Hp t - diagonalHeatPolynomial4 Up 2 t)
      (Hn t - diagonalHeatPolynomial4 Un 2 t) x ∂riemannianVolumeMeasure I M g)
      (𝓝[>] 0) (𝓝 0) := by
  have hmeas (t : ℝ) (ht : 0 < t) : AEStronglyMeasurable
      (fiberSupertrace (Hp t - diagonalHeatPolynomial4 Up 2 t)
        (Hn t - diagonalHeatPolynomial4 Un 2 t)) (riemannianVolumeMeasure I M g) := by
    have heq : fiberSupertrace (Hp t - diagonalHeatPolynomial4 Up 2 t)
        (Hn t - diagonalHeatPolynomial4 Un 2 t) =
      fiberSupertrace (Hp t) (Hn t) - fiberSupertrace
        (diagonalHeatPolynomial4 Up 2 t) (diagonalHeatPolynomial4 Un 2 t) := by
      funext x
      simp only [fiberSupertrace, Pi.sub_apply, map_sub, Complex.sub_re]
      ring
    rw [heq]
    exact (hheat t ht).aestronglyMeasurable.sub (hpoly t).aestronglyMeasurable
  constructor
  · intro t ht ht1
    simpa only [Nat.reduceAdd, Nat.cast_ofNat] using
      integrable_fiberSupertrace_and_integral_bound (riemannianVolumeMeasure I M g)
        (Hp t - diagonalHeatPolynomial4 Up 2 t) (Hn t - diagonalHeatPolynomial4 Un 2 t)
        2 2 C.positiveFiber_finrank C.negativeFiber_finrank
        (fun x => (hbound t ht ht1 x).1) (fun x => (hbound t ht ht1 x).2) (hmeas t ht)
  · exact tendsto_integral_fiberSupertrace_of_uniform_linear_bound
      (riemannianVolumeMeasure I M g)
      (fun t => Hp t - diagonalHeatPolynomial4 Up 2 t)
      (fun t => Hn t - diagonalHeatPolynomial4 Un 2 t)
      2 2 C.positiveFiber_finrank C.negativeFiber_finrank B
      (fun t ht ht1 x => (hbound t ht ht1 x).1)
      (fun t ht ht1 x => (hbound t ht ht1 x).2)
      (fun t ht _ => hmeas t ht)

#check @original_diagonal_error_integrable_bound_and_limit
#print axioms original_diagonal_error_integrable_bound_and_limit

end IndexTheory.SpinCIndex.ProOriginalIntegratedErrorConsumer
