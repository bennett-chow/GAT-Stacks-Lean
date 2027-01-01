/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Sobolev.Nash.Closed.Strong
import RicciFlow.Analysis.Sobolev.LocalGeometry.Coefficient
import RicciFlow.Analysis.Parabolic.LocalHarnack.UniformDiagonal
import RicciFlow.Analysis.Parabolic.LocalHarnack.TimeScale

/-! # Closed local Sobolev from actual local Ricci geometry -/
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Analysis.HeatEquation
open RicciFlow.Analysis.Parabolic
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Sobolev
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The geometric local Sobolev inequality on an actual closed metric, before
absorbing its curvature-dependent mass coefficient into the exponential. No
heat-kernel estimate, global Ricci bound or noncollapsing hypothesis is assumed. -/
theorem closed_local_sobolev_raw
    (g : SmoothRiemannianMetric I M) (hn : 2 ≤ Module.finrank ℝ E)
    {κ r : ℝ} (hκ : 0 ≤ κ) (hr : 0 < r) (o : M)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * r)) (-κ))
    (d : ℕ) (hd : 2 < d) (hnd : Module.finrank ℝ E ≤ d) {f : M → ℝ}
    (hf : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target (f ∘ (extChartAt I α).symm))
    (hfs : Function.support f ⊆ riemannianBallOf g o r) :
    (∫ x, |f x| ^ (2 * (d : ℝ) / (d - 2)) ∂riemannianVolumeMeasure I M g) ^
        (((d : ℝ) - 2) / d) ≤
      (localSobolevBaseConstant (Module.finrank ℝ E) d *
        Real.exp ((5 * ((Module.finrank ℝ E : ℝ) - 1) / d) * Real.sqrt κ * r) *
        r ^ 2 / ((riemannianVolumeMeasure I M g).real (riemannianBallOf g o r)) ^
          (2 / (d : ℝ))) *
        ((∫ x, normGradSqFun g f x ∂riemannianVolumeMeasure I M g) +
          (8 * (1 + κ * r ^ 2) / (3 * r ^ 2)) *
            ∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g) := by
  let μ := riemannianVolumeMeasure I M g
  let C := (2 : ℝ) ^ localLiYauConstant (Module.finrank ℝ E) * Real.exp (1 / 2) *
    (Real.exp (Real.sqrt κ * ((Module.finrank ℝ E : ℝ) - 1) * (5 * r / 2)) *
      (12 * r) ^ d / μ.real (riemannianBallOf g o r))
  have hV : 0 < μ.real (riemannianBallOf g o r) :=
    riemannian_ball_volume_pos_of_compact_enclosure g o hr le_rfl
      ((RiemannianMetricComplete.of_compact g).closedEBall_isCompact o r)
  have hd' : (2 : ℝ) < d := by exact_mod_cast hd
  have hp : 1 < (d : ℝ) / 2 := by linarith
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hh := closed_sobolev_of_local_diagonal_bound g hf hC hp
    (localSobolevHeatTime_pos hκ hr) (fun t ht htT x hx => by
      obtain ⟨hs, hrad⟩ := localSobolevHeatTime_controls hκ hr ht htT
      have hb := local_heatKernel_uniform_diagonal g hn ht hκ hr o hRic hs hrad x
        (hfs hx) d hnd
      simpa only [neg_div] using hb)
  have hq : 2 * ((d : ℝ) / 2) / ((d : ℝ) / 2 - 1) = 2 * (d : ℝ) / (d - 2) := by
    field_simp
  have he : 1 - ((d : ℝ) / 2)⁻¹ = ((d : ℝ) - 2) / d := by field_simp
  have hmass (A : ℝ) : A / (3 * localSobolevHeatTime κ r) =
      (8 * (1 + κ * r ^ 2) / (3 * r ^ 2)) * A := by
    unfold localSobolevHeatTime
    field_simp
  have hcoef := local_sobolev_coefficient_identity (Module.finrank ℝ E) d hd
    (κ := κ) hr hV
  change _ = _ at hcoef
  rw [show 16 * 2 ^ ((2 * ((d : ℝ) / 2) / ((d : ℝ) / 2 - 1)) *
      (1 + ((d : ℝ) / 2)⁻¹)) * (2 ^ ((d : ℝ) / 2 + 1) * C) ^ ((d : ℝ) / 2)⁻¹ = _
      from hcoef, hq, he, hmass] at hh
  exact hh

end RicciFlow.Analysis.Sobolev
