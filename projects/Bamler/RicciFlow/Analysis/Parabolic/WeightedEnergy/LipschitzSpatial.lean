/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WeightedEnergy.SpatialSquare
import RicciFlow.Analysis.Integration.Integral.UniformSquareLimit
import RicciFlow.Analysis.Manifold.CompactSobolevSmoothing
import RicciFlow.Analysis.Sobolev.GradientEnergyContinuity
import RicciFlow.Analysis.Sobolev.CompactEnergy
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-! # Sharp spatial heat inequality for locally Lipschitz weights -/
noncomputable section
open Bundle Manifold MeasureTheory Set DifferentialGeometry Filter
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Uniform and strong-gradient smoothing preserve the sharp weighted spatial
inequality. Only the original weight needs the almost-everywhere gradient bound;
no uniform gradient bound on its smooth approximants is assumed. -/
theorem weighted_spatial_heat_le_of_locallyLipschitz
    (g : SmoothRiemannianMetric I M) (w u : M → ℝ)
    (hw : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (w ∘ (extChartAt I α).symm)) (hw0 : ∀ x, 0 ≤ w x)
    (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) {k : ℝ}
    (hgrad : ∀ᵐ x ∂riemannianVolumeMeasure I M g,
      g.inner x (gradientFun g w x) (gradientFun g w x) ≤ k * w x ^ 2) :
    (∫ x, w x ^ 2 * u x * laplacian (LeviCivita g) g u x
      ∂riemannianVolumeMeasure I M g) ≤
      k * ∫ x, w x ^ 2 * u x ^ 2 ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasure μ := riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
  have hwc := Sobolev.continuous_of_chart_locallyLipschitz hw
  obtain ⟨K, hK, _, hwK, v, hv, hvl, hei, hel⟩ :=
    RicciFlow.Analysis.Manifold.exists_nonneg_smooth_compactSupport_uniform_gradient_approx
      g hw (HasCompactSupport.of_compactSpace _) hw0 isOpen_univ (subset_univ _)
  obtain ⟨he, _, heLimit⟩ :=
    Sobolev.integral_weighted_gradient_energy_tendsto_of_common_support g hK
      (hu.continuous.pow 2) (Eventually.of_forall fun x => sq_nonneg (u x))
      (fun j => (hv j).1) (fun j => (hv j).2.1) hwK hei hel
  have hP : Integrable (fun x => u x * laplacian (LeviCivita g) g u x) μ :=
    (hu.continuous.mul (contMDiff_laplacian_leviCivita g hu).continuous)
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hwc.continuousOn
  have hpair := Integration.Integral.integral_mul_sq_tendsto_of_uniform hP
    (fun j => (hv j).1.continuous.aestronglyMeasurable) (fun x => hB x (mem_univ x)) hvl
  have hpair' : Tendsto (fun j => ∫ x, v j x ^ 2 * u x *
      laplacian (LeviCivita g) g u x ∂μ) atTop
      (𝓝 (∫ x, w x ^ 2 * u x * laplacian (LeviCivita g) g u x ∂μ)) := by
    have hid (f : M → ℝ) :
        (fun x => f x ^ 2 * u x * laplacian (LeviCivita g) g u x) =
        (fun x => u x * laplacian (LeviCivita g) g u x * f x ^ 2) := by
      funext x
      ring
    simp_rw [hid]
    exact hpair
  have hle : (∫ x, w x ^ 2 * u x * laplacian (LeviCivita g) g u x ∂μ) ≤
      ∫ x, u x ^ 2 * g.inner x (gradientFun g w x) (gradientFun g w x) ∂μ := by
    apply le_of_tendsto_of_tendsto hpair' heLimit
    apply Eventually.of_forall
    intro j
    dsimp only [μ]
    rw [weighted_spatial_square g (v j) u (hv j).1 hu]
    have hn : 0 ≤ ∫ x, g.inner x (gradientFun g (fun y => v j y * u y) x)
        (gradientFun g (fun y => v j y * u y) x) ∂μ :=
      integral_nonneg fun x => metric_inner_self_nonneg g x _
    dsimp only [μ] at hn
    simp only [Pi.pow_apply]
    linarith only [hn]
  have hm : Integrable (fun x => w x ^ 2 * u x ^ 2) μ :=
    ((hwc.pow 2).mul (hu.continuous.pow 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply hle.trans
  rw [← integral_const_mul]
  apply integral_mono_ae he (hm.const_mul k)
  filter_upwards [hgrad] with x hx
  calc
    _ ≤ u x ^ 2 * (k * w x ^ 2) := mul_le_mul_of_nonneg_left hx (sq_nonneg _)
    _ = _ := by ring

end RicciFlow.Analysis.Parabolic
