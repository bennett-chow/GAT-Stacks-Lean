/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.DistanceExponential
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness
import Mathlib.Tactic

/-! # Actual Gaussian integrability for complete metrics with a Ricci lower bound -/
noncomputable section
open Bundle Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.BonnetMyers
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Integration

/-- Completing the square dominates a Gaussian by any exponential distance
weight, with an explicit finite coefficient. -/
theorem gaussian_le_linear_exponential {c A d : ℝ} (hc : 0 < c) :
    Real.exp (-c * d ^ 2) ≤ Real.exp (A ^ 2 / (4 * c)) * Real.exp (-A * d) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hid : A ^ 2 / (4 * c) + -A * d - (-c * d ^ 2) = (A - 2 * c * d) ^ 2 / (4 * c) := by
    field_simp
    ring
  have hdiff : 0 ≤ A ^ 2 / (4 * c) + -A * d - (-c * d ^ 2) := by
    rw [hid]
    positivity
  linarith

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every positive Gaussian decay is integrable against the actual volume of
a complete metric with the displayed Ricci lower bound. The curvature may be
negative, and no noncollapsing or compactness is assumed. -/
theorem integrable_actual_gaussian_of_ricci_lower
    (g : SmoothRiemannianMetric I M) (hc : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (p : M) {κ c : ℝ} (hκ : 0 ≤ κ) (hcpos : 0 < c)
    (hRic : ∀ z : M, ∀ v : TangentSpace I z, -κ * g.inner z v v ≤ ricciTensor g z v v) :
    Integrable (fun x => Real.exp (-c * (riemannianEDistOf g p x).toReal ^ 2))
      (riemannianVolumeMeasure I M g) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hnR : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hcast : ((Module.finrank ℝ E - 1 : ℕ) : ℝ) = (Module.finrank ℝ E : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Module.finrank ℝ E), Nat.cast_one]
  have hRic' : RicciBoundedBelow g (-(((Module.finrank ℝ E - 1 : ℕ) : ℝ) *
      (Real.sqrt κ) ^ 2)) := by
    intro z v
    rw [hcast, Real.sq_sqrt hκ]
    have hv : 0 ≤ g.inner z v v := by
      by_cases hv0 : v = 0
      · simp only [hv0, map_zero]
        exact le_rfl
      · exact (g.pos z v hv0).le
    exact (mul_le_mul_of_nonneg_right (by nlinarith :
      -(((Module.finrank ℝ E : ℝ) - 1) * κ) ≤ -κ) hv).trans (hRic z v)
  let A := Real.sqrt κ * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + Module.finrank ℝ E + 1
  have hi := integrable_exp_neg_mul_riemannianEDistOf g hc p (Real.sqrt_nonneg κ) hRic'
    (show Real.sqrt κ * ((Module.finrank ℝ E - 1 : ℕ) : ℝ) + Module.finrank ℝ E < A by
      dsimp only [A]; linarith)
  have hd : Continuous (fun x => (riemannianEDistOf g p x).toReal) :=
    ENNReal.continuousOn_toReal.comp_continuous
      (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist g p)
      (fun x => riemannianEDistOf_ne_top g p x)
  have hf : Continuous (fun x => Real.exp (-c * (riemannianEDistOf g p x).toReal ^ 2)) :=
    Real.continuous_exp.comp (continuous_const.mul (hd.pow 2))
  apply (hi.const_mul (Real.exp (A ^ 2 / (4 * c)))).mono' hf.aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact gaussian_le_linear_exponential hcpos

end RicciFlow.Analysis.Integration
