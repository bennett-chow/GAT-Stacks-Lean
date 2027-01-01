/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.ActualGaussianIntegrability
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # One integrable Gaussian for a closed positive time window -/
noncomputable section
open Bundle Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Integration

/-- The same Gaussian dominates all time scales in a fixed positive window. -/
theorem gaussian_time_window_bound (n : ℕ) {C c δ τ H d : ℝ}
    (hC : 0 ≤ C) (hc : 0 < c) (hδ : 0 < δ) (hδτ : δ ≤ τ) (hτH : τ ≤ H) :
    C * τ ^ (-(n : ℝ) / 2) * Real.exp (-(d ^ 2) / (c * τ)) ≤
      C * δ ^ (-(n : ℝ) / 2) * Real.exp (-(d ^ 2) / (c * H)) := by
  have hτ : 0 < τ := hδ.trans_le hδτ
  have hnneg : -(n : ℝ) / 2 ≤ 0 := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hp := Real.rpow_le_rpow_of_nonpos hδ hδτ hnneg
  have he : Real.exp (-(d ^ 2) / (c * τ)) ≤ Real.exp (-(d ^ 2) / (c * H)) := by
    apply Real.exp_le_exp.mpr
    have hh := div_le_div_of_nonneg_left (sq_nonneg d) (mul_pos hc hτ)
      (mul_le_mul_of_nonneg_left hτH hc.le)
    simpa only [neg_div] using neg_le_neg hh
  exact mul_le_mul (mul_le_mul_of_nonneg_left hp hC) he (Real.exp_pos _).le
    (mul_nonneg hC (Real.rpow_nonneg hδ.le _))

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A single explicit integrable Gaussian dominates every dimensional heat
scale on the original closed positive time window for the actual complete metric. -/
theorem actual_uniform_integrable_gaussian_majorant
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (p : M) {κ C c δ T : ℝ}
    (hκ : 0 ≤ κ) (hC : 0 ≤ C) (hc : 0 < c) (hδ : 0 < δ) (hδT : δ ≤ T)
    (hRic : ∀ z : M, ∀ v : TangentSpace I z, -κ * g.inner z v v ≤ ricciTensor g z v v) :
    Integrable (fun x => C * δ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-(riemannianEDistOf g p x).toReal ^ 2 / (c * T)))
      (riemannianVolumeMeasure I M g) ∧
    ∀ τ ∈ Icc δ T, ∀ x : M,
      C * τ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-(riemannianEDistOf g p x).toReal ^ 2 / (c * τ)) ≤
      C * δ ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-(riemannianEDistOf g p x).toReal ^ 2 / (c * T)) := by
  have hT : 0 < T := hδ.trans_le hδT
  have hi := integrable_actual_gaussian_of_ricci_lower g hg hn p hκ
    (by positivity : 0 < 1 / (c * T)) hRic
  have he (x : M) : -(1 / (c * T)) * (riemannianEDistOf g p x).toReal ^ 2 =
      -(riemannianEDistOf g p x).toReal ^ 2 / (c * T) := by ring
  simp_rw [he] at hi
  exact ⟨hi.const_mul _, fun τ hτ x => gaussian_time_window_bound _ hC hc hδ hτ.1 hτ.2⟩

end RicciFlow.Analysis.Integration
