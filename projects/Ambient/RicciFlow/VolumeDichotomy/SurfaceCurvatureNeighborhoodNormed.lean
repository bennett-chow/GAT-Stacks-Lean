/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.WorldlineCurvatureMass
import RicciFlow.VolumeDichotomy.SpatialScalarNoncollapse
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ScalarScaleComparison

/-! # Actual curvature-scale neighborhoods and positive surface curvature mass

The pinned inverse-square-root gradient calculation supplies scalar comparability
on genuine metric balls. Scalar spatial noncollapse then supplies their area.
No preexisting scalar upper bound, ordinary time flow or total-curvature bound
is used in this local geometric step.
-/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Each point with S≥1 has a genuine curvature-scale ball inside the unit ball
carrying a fixed positive amount of the actual scalar-curvature measure. -/
theorem surface_curvature_scale_mass_normed
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 2)
    {η κ : ℝ} (hη : 0 < η) (hηtwo : 2 ≤ η) (hκ : 0 ≤ κ)
    (hpos : ∀ x, 0 < metricScalarAt g x)
    (hgrad : ∀ x (v : TangentSpace I x),
      |(show ℝ from mfderiv I 𝓘(ℝ, ℝ) (metricScalarAt g) x v)| ≤
        η * metricScalarAt g x * Real.sqrt (metricScalarAt g x) *
          Real.sqrt (g.inner x v v))
    (hnc : SpatialScalarNoncollapse g κ) (x : M) (hx : 1 ≤ metricScalarAt g x) :
    ∃ A : Set M, MeasurableSet A ∧ A ⊆ riemannianBallOf g x 1 ∧
      ENNReal.ofReal ((4/9:ℝ) * (κ / η ^ 2)) ≤
        ((riemannianVolumeMeasure I M g).withDensity
          (fun z => ENNReal.ofReal (metricScalarAt g z))) A := by
  let Q := metricScalarAt g x
  let r := η⁻¹ / Real.sqrt Q
  have hQ : 0 < Q := hpos x
  have hs : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hr : 0 < r := div_pos (inv_pos.mpr hη) hs
  have hsquare : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ.le
  have hcomp := scalar_spatial_scale_comparison g hη hpos hgrad
  have hinv : (r⁻¹) ^ 2 = η ^ 2 * Q := by
    dsimp [r]
    rw [inv_div,div_eq_mul_inv,inv_inv,mul_pow,hsquare]
    ring
  have hbound (z : M) (hz : z ∈ riemannianBallOf g x r) :
      (4/9:ℝ) * Q ≤ metricScalarAt g z ∧ metricScalarAt g z ≤ 4 * Q :=
    hcomp x z (le_of_lt hz)
  have harea := hnc x r hr (by
    intro z hz
    rw [hinv]
    have hh := (hbound z hz).2
    nlinarith [mul_nonneg (by nlinarith : 0 ≤ η ^ 2 - 4) hQ.le])
  rw [hdim] at harea
  have hrpow : r ^ 2 = (η ^ 2)⁻¹ / Q := by
    dsimp [r]
    rw [div_pow,inv_pow,hsquare]
  have harea' : ENNReal.ofReal ((κ / η ^ 2) / Q) ≤
      riemannianVolumeMeasure I M g (riemannianBallOf g x r) := by
    convert harea using 1
    rw [hrpow]
    congr 1
    ring
  have hroot : 1 ≤ Real.sqrt Q := by
    have hnonneg := Real.sqrt_nonneg Q
    change 1 ≤ Q at hx
    nlinarith
  have hrone : r ≤ 1 := (div_le_one hs).mpr
    (((inv_le_one₀ hη).mpr (by linarith)).trans hroot)
  let A := riemannianBallOf g x r
  have hA : MeasurableSet A :=
    (Geometry.Riemannian.continuous_riemannianEDist g x).isOpen_preimage _ isOpen_Iio
      |>.measurableSet
  refine ⟨A,hA,?_,?_⟩
  · intro z hz
    exact hz.trans_le (ENNReal.ofReal_le_ofReal hrone)
  · exact curvature_mass_lower_of_scalar_and_area (riemannianVolumeMeasure I M g)
      (metricScalarAt g) hA hQ (by norm_num : (0:ℝ) ≤ 4/9)
      (div_nonneg hκ (sq_nonneg η)) (fun z hz => (hbound z hz).1) harea'

end RicciFlow.VolumeDichotomy
