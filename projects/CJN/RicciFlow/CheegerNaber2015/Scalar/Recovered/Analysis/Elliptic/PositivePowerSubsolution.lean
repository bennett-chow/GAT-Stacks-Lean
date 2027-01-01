/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.PositivePowerEnergy

/-! Positive powers preserve a scalar subsolution with the exact linear potential. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry
open Geometry.Operator Geometry.Connection Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- For exponent at least one, the positive power is a subsolution with the
potential multiplied by that exponent. No sign on the potential is needed. -/
theorem neg_mul_rpow_le_laplacian_rpow
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    {x : M} (hx : x ∈ U) (hpos : 0 < f x) {p κ : ℝ} (hp : 1 ≤ p)
    (hΔ : -κ * f x ≤ laplacian (LeviCivita g) g f x) :
    -(p * κ) * f x ^ p ≤ laplacian (LeviCivita g) g (fun y => f y ^ p) x := by
  have hh := normGradSq_rpow_half_le_laplacian_rpow g hU hf hx hpos hp hΔ
  have hc : 0 ≤ 4 * (p - 1) / p := div_nonneg
    (mul_nonneg (by norm_num) (by linarith)) (by linarith)
  have hn := mul_nonneg hc (normGradSqFun_nonneg g (fun y => f y ^ (p / 2)) x)
  linarith only [hh, hn]
end DifferentialGeometry
