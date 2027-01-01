/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WeightedEnergy.CompactSpatialSquare
import RicciFlow.Analysis.Sobolev.ProductGradientLimit
import RicciFlow.Analysis.Integration.Integral.UniformSquareLimit
import RicciFlow.Analysis.Manifold.CompactSobolevSmoothing
import RicciFlow.Analysis.Sobolev.GradientEnergyContinuity
import RicciFlow.Analysis.Sobolev.CompactEnergy
import DifferentialGeometry.Geometry.Operator.LaplacianRegularity

/-! # Local exact spatial energy for compact Lipschitz cutoffs -/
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
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Compact locally Lipschitz cutoffs retain the full spatial energy identity
on the actual noncompact manifold. One common-support approximation is used
through the product-gradient and scalar-pairing limits. -/
theorem weighted_spatial_square_of_compact_locallyLipschitz
    (g : SmoothRiemannianMetric I M) (w u : M → ℝ)
    (hw : ∀ α : M, LocallyLipschitzOn (extChartAt I α).target
      (w ∘ (extChartAt I α).symm)) (hw0 : ∀ x, 0 ≤ w x)
    (hwc : HasCompactSupport w) (hu : ContMDiff I 𝓘(ℝ, ℝ) ∞ u) :
    (∫ x, w x ^ 2 * u x * laplacian (LeviCivita g) g u x
      ∂riemannianVolumeMeasure I M g) =
      -(∫ x, g.inner x (gradientFun g (fun y => u y * w y) x)
        (gradientFun g (fun y => u y * w y) x) ∂riemannianVolumeMeasure I M g) +
      ∫ x, u x ^ 2 * g.inner x (gradientFun g w x) (gradientFun g w x)
        ∂riemannianVolumeMeasure I M g := by
  let μ := riemannianVolumeMeasure I M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  have hwcont := Sobolev.continuous_of_chart_locallyLipschitz hw
  obtain ⟨K, hK, _, hwK, v, hv, hvl, hei, hel⟩ :=
    RicciFlow.Analysis.Manifold.exists_nonneg_smooth_compactSupport_uniform_gradient_approx
      g hw hwc hw0 isOpen_univ (subset_univ _)
  obtain ⟨_, _, heLimit⟩ :=
    Sobolev.integral_weighted_gradient_energy_tendsto_of_common_support g hK
      (hu.continuous.pow 2) (Eventually.of_forall fun x => sq_nonneg (u x))
      (fun j => (hv j).1) (fun j => (hv j).2.1) hwK hei hel
  obtain ⟨hpei, hpel⟩ := Sobolev.integral_gradient_error_mul_tendsto_zero g hK hu
    (fun j => (hv j).1.continuous) hwcont (fun j => (hv j).2.1) hwK
    (fun j => Eventually.of_forall ((hv j).1.mdifferentiable (by simp)))
    (Integration.Measure.ae_mdifferentiableAt_of_chart_locallyLipschitz g hw)
    hvl hei hel
  have hps (f : M → ℝ) : tsupport (fun x => u x * f x) ⊆ tsupport f :=
    tsupport_mul_subset_right
  obtain ⟨_, _, hpLimit⟩ :=
    Sobolev.integral_weighted_gradient_energy_tendsto_of_common_support g hK
      (w := fun _ => (1 : ℝ)) continuous_const (Eventually.of_forall fun _ => zero_le_one)
      (fun j => hu.mul (hv j).1) (fun j => (hps (v j)).trans (hv j).2.1)
      ((hps w).trans hwK) hpei hpel
  simp only [one_mul] at hpLimit
  have hP : IntegrableOn (fun x => u x * laplacian (LeviCivita g) g u x) K μ :=
    (hu.continuous.mul (contMDiff_laplacian_leviCivita g hu).continuous)
      |>.continuousOn.integrableOn_compact hK
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hwcont.continuousOn
  have hwall (x : M) : ‖w x‖ ≤ max B 0 := by
    by_cases hx : x ∈ K
    · exact (hB x hx).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hwK h)), norm_zero]
      exact le_max_right _ _
  have hpair := Integration.Integral.integral_mul_sq_tendsto_of_uniform hP
    (fun j => (hv j).1.continuous.aestronglyMeasurable) hwall hvl
  have hz (f : M → ℝ) (hf : tsupport f ⊆ K) (x : M) (hx : x ∉ K) :
      u x * laplacian (LeviCivita g) g u x * f x ^ 2 = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hf h))]
    ring
  have hid (f : M → ℝ) (hf : tsupport f ⊆ K) :
      (∫ x in K, u x * laplacian (LeviCivita g) g u x * f x ^ 2 ∂μ) =
      ∫ x, f x ^ 2 * u x * laplacian (LeviCivita g) g u x ∂μ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (hz f hf)]
    apply integral_congr_ae
    exact Eventually.of_forall (fun x => by ring)
  rw [hid w hwK] at hpair
  have hpair' := hpair.congr' (Eventually.of_forall fun j => hid (v j) (hv j).2.1)
  have hr := hpLimit.neg.add heLimit
  apply tendsto_nhds_unique hpair'
  apply hr.congr'
  apply Eventually.of_forall
  intro j
  have hvcompact : HasCompactSupport (v j) :=
    hK.of_isClosed_subset (isClosed_tsupport _) (hv j).2.1
  have hs := weighted_spatial_square_of_compactSupport g (v j) u (hv j).1 hu hvcompact
  have heq : (fun y => v j y * u y) = (fun y => u y * v j y) := by
    funext y
    exact mul_comm _ _
  rw [heq] at hs
  exact hs.symm

end RicciFlow.Analysis.Parabolic
