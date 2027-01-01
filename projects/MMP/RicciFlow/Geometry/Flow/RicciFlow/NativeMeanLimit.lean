/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeCommonSlope

/-! # Passage to a fixed bounded test in a proper mean estimate -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow

/-- The window is fixed before the compact exhaustion. The additive
cost can have a different rate on each window. -/
def nativeMeanLimitContract : Prop :=
  ∀ (s b q R : ℝ) (A : ℝ → ℝ) (X Y : ℕ → ℝ) (d : ℕ → ℝ) (x y : ℝ),
    s < b → IntegrableOn A (Ioc s b) → Tendsto d atTop (𝓝 0) →
    Tendsto X atTop (𝓝 x) → Tendsto Y atTop (𝓝 y) →
    (∀ j, Real.sqrt q * |Y j - X j| ≤
      (∫ t in Ioc s b, 16 * A t + d j) + R * (b - s)) →
    Real.sqrt q * |y - x| ≤ 16 * (∫ t in Ioc s b, A t) + R * (b - s)

/-- Take the limit on a single proper window. Only endpoint
convergence and the integral of the constant error enter. -/
theorem native_mean_limit : nativeMeanLimitContract := by
  intro s b q R A X Y d x y hs ha hd hx hy h
  have hh : Tendsto (fun j => 16 * (∫ t in Ioc s b, A t) +
      (b - s) * d j + R * (b - s)) atTop
      (𝓝 (16 * (∫ t in Ioc s b, A t) + R * (b - s))) := by
    simpa only [mul_zero, add_zero] using
      ((hd.const_mul (b - s)).const_add (16 * ∫ t in Ioc s b, A t)).add_const (R * (b - s))
  apply le_of_tendsto_of_tendsto ((hy.sub hx).abs.const_mul (Real.sqrt q)) hh
  filter_upwards [] with j
  have hi : IntegrableOn (fun _ => d j) (Ioc s b) := integrableOn_const measure_Ioc_lt_top.ne
  have hj := h j
  rw [integral_add (ha.const_mul 16) hi, integral_const_mul, setIntegral_const,
    Real.volume_real_Ioc_of_le hs.le, smul_eq_mul] at hj
  exact hj

end DifferentialGeometry.PDE.RicciFlow
end
