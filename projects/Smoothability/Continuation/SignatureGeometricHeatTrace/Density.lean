import Continuation.SignatureGeometricHeatTrace.Eigenforms
import Continuation.SignatureGeometricHeatTrace.CauchySchwarz
import Continuation.SignatureSpectralStar.L2Star
import Continuation.SignatureNativeHeatSummability.Summability
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The scalar spectral density of the star-inserted two-form heat flow -/
noncomputable section
open Manifold DifferentialGeometry Module.End MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace Topology

namespace IndexTheory.Analysis
variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [BoundarylessManifold I M] [T2Space M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private abbrev Mode (g : SmoothRiemannianMetric I M) :=
  Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
    Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))

/-- A single ordered-metric term in the signed two-form heat density. -/
def starDensityTerm (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (t : ℝ) (i : Mode g) (x : M) : ℝ :=
  2 * Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t) *
    metricExteriorInnerAt g x (metricHodgeStarTwoForm g o (hodgeTwoFormEigenform g o i) x)
      (hodgeTwoFormEigenform g o i x)

/-- The scalar spectral density of star-inserted heat flow, with the factor
converting the actual tensor-normalized eigenbasis to the exterior metric. -/
def twoFormStarHeatDensity (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (t : ℝ) (x : M) : ℝ :=
  ∑' i : Mode g, starDensityTerm g o t i x

theorem densityTerm_integrable (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (t : ℝ) (i : Mode g) :
    Integrable (starDensityTerm g o t i) (riemannianVolumeMeasure I M g) :=
  (integrable_metricExteriorInnerAt g
    (metricHodgeStarTwoForm g o (hodgeTwoFormEigenform g o i))
      (hodgeTwoFormEigenform g o i)).const_mul _

omit [BoundarylessManifold I M] in
private theorem integral_star_smooth_weight (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α : DifferentialForm I M 2) (w : ℝ)
    (v : (tensorL2AlternatingProjection g 2).range) (hv : smoothFormToAlternatingL2 g 2 α = v) :
    (∫ x, (2 * w) * metricExteriorInnerAt g x (metricHodgeStarTwoForm g o α x) (α x)
      ∂riemannianVolumeMeasure I M g) = inner ℝ (metricHodgeStarTwoFormL2 g o (w • v)) v := by
  let S := metricHodgeStarTwoFormL2 g o
  have hs : inner ℝ (S v) v = 2 * metricFormL2Inner g (metricHodgeStarTwoForm g o α) α := by
    rw [← hv]
    change inner ℝ (metricHodgeStarTwoFormL2 g o (smoothFormToAlternatingL2 g 2 α)) _ = _
    rw [metricHodgeStarTwoFormL2_smoothForm]
    simpa only [Nat.factorial_two, Nat.cast_ofNat] using
      smoothFormToAlternatingL2_inner g (metricHodgeStarTwoForm g o α) α
  calc
    _ = w * (2 * metricFormL2Inner g (metricHodgeStarTwoForm g o α) α) := by
      rw [integral_const_mul]
      unfold metricFormL2Inner
      ring
    _ = w * inner ℝ (S v) v := congrArg (w * ·) hs.symm
    _ = inner ℝ (S (w • v)) v :=
      (real_inner_smul_left (S v) v w).symm.trans
        (congrArg (fun z => inner ℝ z v) (S.map_smul w v).symm)

theorem integral_densityTerm (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) {t : ℝ} (ht : 0 < t) (i : Mode g) :
    (∫ x, starDensityTerm g o t i x ∂riemannianVolumeMeasure I M g) =
      ⟪metricHodgeStarTwoFormL2 g o
        (twoFormHeatSemigroup g o t (twoFormCurvatureShiftedResolventEigenbasis g i)),
        twoFormCurvatureShiftedResolventEigenbasis g i⟫_ℝ := by
  let b := twoFormCurvatureShiftedResolventEigenbasis g i
  let w := Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t)
  have h : twoFormHeatSemigroup g o t b = w • b := twoFormHeatSemigroup_apply_basis g o ht.le i
  exact (integral_star_smooth_weight g o (hodgeTwoFormEigenform g o i) w b
    (hodgeTwoFormEigenform_toL2 g o i)).trans
    (congrArg (fun z => inner ℝ (metricHodgeStarTwoFormL2 g o z) b) h.symm)

/-- The sum over all modes of their individual absolute integrals converges at each
positive time. Each integral of an absolute value is bounded by that mode's heat weight. -/
theorem summable_integral_norm_starDensityTerm (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) {t : ℝ} (ht : 0 < t) :
    Summable (
      fun i : Mode g => ∫ x, ‖starDensityTerm g o t i x‖ ∂riemannianVolumeMeasure I M g) := by
  apply (summable_twoFormHeat_weights g o ht).of_norm_bounded
  intro i
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  let w := Real.exp (-((i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)) * t)
  let α := hodgeTwoFormEigenform g o i
  have hw : 0 ≤ 2 * w := mul_nonneg (by norm_num) (Real.exp_nonneg _)
  have hnorm : 2 * metricFormL2Inner g α α = 1 := by
    simpa only [α, ite_true, eq_self] using metricFormL2Inner_hodgeTwoFormEigenform g o i i
  calc
    _ ≤ ∫ x, (2 * w) * metricExteriorInnerAt g x (α x) (α x) ∂riemannianVolumeMeasure I M g := by
      apply integral_mono (densityTerm_integrable g o t i).norm
        ((integrable_metricExteriorInnerAt g α α).const_mul _)
      intro x
      change ‖(2 * w) * metricExteriorInnerAt g x (metricHodgeStarTwoForm g o α x) (α x)‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
      exact mul_le_mul_of_nonneg_left (abs_metricExteriorInnerAt_hodgeStarTwoForm_le g o α x) hw
    _ = w * (2 * metricFormL2Inner g α α) := by
      rw [integral_const_mul]
      unfold metricFormL2Inner
      ring
    _ = _ := by rw [hnorm, mul_one]

end IndexTheory.Analysis
