/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Probability.Gaussian.QuantileCalculus
import RicciFlow.Probability.Gaussian.IntervalMass
import DifferentialGeometry.Geometry.Metric.SmoothLipschitz
import DifferentialGeometry.Geometry.Metric.Distance.Topology
/-! # Sharp Gaussian oscillation from an intrinsic differential bound -/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold MeasureTheory ProbabilityTheory
open scoped ContDiff Topology Manifold ENNReal NNReal
open DifferentialGeometry
namespace DifferentialGeometry.Geometry
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [PreconnectedSpace M]

/-- The intrinsic C1 profile gradient bound gives a global sharp Gaussian oscillation bound. -/
theorem abs_sub_le_gaussian_profile_of_differential_bound
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {C : ℝ} (hC : 0 < C)
    (hu : ContMDiff I 𝓘(ℝ) 1 u) (hi : ∀ x, u x ∈ Ioo (0 : ℝ) 1)
    (hdu : ∀ (x : M) (v : TangentSpace I x),
      |mvfderiv I u x v| ≤
        Real.sqrt (g.inner x v v) * (standardGaussianProfile (u x) * C))
    (x y : M) :
    |u x-u y| ≤ 2*cdf (gaussianReal 0 1)
      (C*(riemannianEDistOf g x y).toReal/2)-1 := by
  let q : M → ℝ := fun z => gaussianQuantile 0 1 (u z)
  have hq : ContMDiff I 𝓘(ℝ) 1 q := by
    intro z
    exact ((contDiffOn_standardGaussianQuantile.of_le
      (show (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω) by simp)).contDiffAt
      (isOpen_Ioo.mem_nhds (hi z))).contMDiffAt.comp z hu.contMDiffAt
  have hd (z : M) (v : TangentSpace I z) :
      mvfderiv I q z v =
        (standardGaussianProfile (u z))⁻¹ * mvfderiv I u z v := by
    have h := (hasDerivAt_standardGaussianQuantile (hi z)).hasFDerivAt
    change mvfderiv I ((gaussianQuantile 0 1) ∘ u) z v = _
    rw [mvfderiv_comp_apply z h.differentiableAt.mdifferentiableAt
      (hu.mdifferentiableAt (by simp)), mvfderiv_eq_fderiv, h.fderiv]
    change (mvfderiv I u z v)*(standardGaussianProfile (u z))⁻¹ = _
    ring
  let c : ℝ≥0 := ⟨C,hC.le⟩
  have hb (z : M) (v : TangentSpace I z) :
      ‖(show ℝ from mfderiv I 𝓘(ℝ) q z v)‖ ≤ c * Real.sqrt (g.inner z v v) := by
    change |mvfderiv I q z v| ≤ C * Real.sqrt (g.inner z v v)
    rw [hd,abs_mul,abs_of_pos (inv_pos.mpr (standardGaussianProfile_pos (hi z)))]
    calc
      _ ≤ (standardGaussianProfile (u z))⁻¹ *
          (Real.sqrt (g.inner z v v)*(standardGaussianProfile (u z)*C)) :=
        mul_le_mul_of_nonneg_left (hdu z v)
          (inv_nonneg.mpr (standardGaussianProfile_pos (hi z)).le)
      _ = C * Real.sqrt (g.inner z v v) := by
        field_simp [(standardGaussianProfile_pos (hi z)).ne']
  have he := edist_map_le_of_metric_mfderiv_bound g
    (show 0 < c from hC) hq hb x y
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (riemannianEDistOf_ne_top g x y)) he
  have hQ : |q x-q y| ≤ C*(riemannianEDistOf g x y).toReal := by
    rw [ENNReal.toReal_mul] at hr
    change (edist (q x) (q y)).toReal ≤ C*(riemannianEDistOf g x y).toReal at hr
    simpa only [edist_dist, Real.dist_eq, ENNReal.toReal_ofReal (abs_nonneg _)] using hr
  exact abs_sub_le_gaussian_profile_of_quantile_bound (hi x) (hi y)
    (mul_nonneg hC.le ENNReal.toReal_nonneg) hQ
end DifferentialGeometry.Geometry
