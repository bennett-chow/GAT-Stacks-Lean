/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.IntrinsicRankOneDerivatives
import RicciFlow.VolumeDichotomy.HighPowerQuotients
import RicciFlow.VolumeDichotomy.RankOneScalarGradient
import RicciFlow.VolumeDichotomy.RankOneScalarLaplacian

/-! # Scalar derivative limits used in the two signed weights -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor.Coordinates
open scoped Matrix Matrix.Norms.Frobenius BigOperators

/-- Both normalized scalar derivatives vanish along every rank-one scalar-end sequence.
The frame, its limit and the original center sequence occur in both limits. -/
def RankOneFrameScalarLimits (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : Prop :=
  ∀ (v : ℕ → ScalarSectionalFrame g f) {B : Matrix (Fin 3) (Fin 3) ℝ},
    Tendsto (fun n => (v n).matrix) atTop (𝓝 B) → B.rank = 1 →
    Tendsto (fun n => f (v n).center) atTop atTop →
    Tendsto (fun n => metricScalarAt g (v n).center / f (v n).center) atTop (𝓝 0) →
    Tendsto (fun n => scalarGradientRatio g (v n).center) atTop (𝓝 0) ∧
      Tendsto (fun n => |laplacian (LeviCivita g) g (metricScalarAt g) (v n).center| /
        metricScalarAt g (v n).center ^ 2) atTop (𝓝 0)

/-- The first two intrinsic curvature derivative estimates of Proposition 2.2
control the original scalar gradient and Laplacian on the very same sequence. -/
theorem scalar_ratios_of_intrinsic_rank_one_derivatives [NeZero (Module.finrank ℝ E)]
    (v : ℕ → ScalarSectionalFrame g f) (hdecay : IntrinsicRankOneDerivativeDecay v) :
    Tendsto (fun n => scalarGradientRatio g (v n).center) atTop (𝓝 0) ∧
      Tendsto (fun n => |laplacian (LeviCivita g) g (metricScalarAt g) (v n).center| /
        metricScalarAt g (v n).center ^ 2) atTop (𝓝 0) := by
  constructor
  · apply scalarGradientRatio_tendsto_zero_of_curvDerivNorm g (fun n => (v n).center)
      (fun n => (v n).scalar_pos)
    convert hdecay.1 1 le_rfl using 1
    norm_num
  · have hjet : Tendsto (fun n => curvDerivNorm 2 g (v n).center /
        metricScalarAt g (v n).center ^ 2) atTop (𝓝 0) := by
      convert hdecay.1 2 (by decide) using 1
      funext n
      norm_num [Real.rpow_neg (v n).scalar_pos.le,div_eq_inv_mul]
    let C := (Module.finrank ℝ E : ℝ)^6
    apply squeeze_zero (fun n => div_nonneg (abs_nonneg _) (sq_nonneg _))
      (g := fun n => C * (curvDerivNorm 2 g (v n).center / metricScalarAt g (v n).center ^ 2))
    · intro n
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (abs_scalarLaplacian_le_curvDerivNorm g _) (sq_nonneg _)
    · simpa using hjet.const_mul C

end RicciFlow.VolumeDichotomy
