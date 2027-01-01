/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeShiftedEdge

/-! # The uniform cost of a fixed cap on each offset interval -/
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

/-- An explicit error for a fixed length, before any choice of test. -/
def nativeProfileCostContract : Prop :=
  ∀ C L : ℝ, 0 ≤ C → 0 ≤ L →
    let cap := Real.exp (L ^ 2 / 4 + 3 * L)
    let ε := fun i : ℕ => cap * C * ((1 : ℝ) / 2) ^ (i + 1) * L ^ 2
    Tendsto ε atTop (𝓝 0) ∧
    ∀ (i : ℕ) (j m : ℝ), j ∈ Icc 0 L →
      |m - j| ≤ C * ((1 : ℝ) / 2) ^ (i + 1) * L →
      cap * (j * (j - m)) ≤ ε i

/-- The cap multiplies only the geometric tail. No rate is asserted
when the offset interval varies with the index. -/
theorem native_profile_cost : nativeProfileCostContract := by
  intro C L hC hL cap ε
  constructor
  · have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have hs : Tendsto (fun i : ℕ => ((1 : ℝ) / 2) ^ (i + 1)) atTop (𝓝 0) := by
      simpa only [pow_succ, zero_mul] using ht.mul_const (1 / 2)
    simpa only [ε, zero_mul, mul_zero] using (hs.const_mul (cap * C)).mul_const (L ^ 2)
  intro i j m hj hm
  let R := C * ((1 : ℝ) / 2) ^ (i + 1) * L
  have hR : 0 ≤ R := by unfold R; positivity
  have he : j * (j - m) ≤ L * R :=
    mul_le_mul_of_nonneg_left (show j - m ≤ R by
      rw [← neg_sub]
      exact (neg_le_abs _).trans hm) hj.1 |>.trans (mul_le_mul_of_nonneg_right hj.2 hR)
  calc
    _ ≤ cap * (L * R) := mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
    _ = ε i := by unfold R ε; ring

end DifferentialGeometry.PDE.RicciFlow
end
