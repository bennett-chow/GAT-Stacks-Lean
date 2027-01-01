/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Elliptic.DistributionalSupersolution
import DifferentialGeometry.Bundle.SmoothScalarGerm
import DifferentialGeometry.Geometry.Curvature.Metric.Defs
import DifferentialGeometry.Analysis.Calculus.ContDiff.Support

/-! # The genuine local Poisson lift has the intrinsic metric trace equation -/

noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
open DifferentialGeometry.Analysis.Laplacian.ChartLocalLaplacian
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Laplacian.DistributionalSupersolution
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy.Closing

private theorem compact_smooth_germ
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {U : Set V} (op : IsOpen U) {u : V → ℝ} (smooth : ContDiffOn ℝ ∞ u U)
    {y : V} (hy : y ∈ U) :
    ∃ ψ : V → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U ∧
      ψ =ᶠ[𝓝 y] u := by
  obtain ⟨F, sf, equal⟩ := exists_smooth_germ (I := 𝓘(ℝ, V)) op hy
    (contMDiffOn_iff_contDiffOn.mpr smooth)
  obtain ⟨χ, _, sub⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, V)) y).mem_iff.mp (op.mem_nhds hy)
  have sχ : ContDiff ℝ ∞ (χ : V → ℝ) := contMDiff_iff_contDiff.mp
    (χ.contMDiff.of_le (by exact_mod_cast le_top))
  refine ⟨fun z => χ z * F z, sχ.mul (contMDiff_iff_contDiff.mp sf),
    χ.hasCompactSupport.mul_right, tsupport_mul_subset_left.trans sub, ?_⟩
  filter_upwards [χ.eventuallyEq_one, equal] with z hz heq
  rw [hz, Pi.one_apply, one_mul, heq]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
local notation "V" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [I.Boundaryless] [T2Space M] in
/-- The literal local Euclidean-coordinate lift is smooth on its genuine
source-chart preimage. The inverse chart is never used outside its target. -/
theorem local_coordinate_lift_contMDiffOn (α : M) {U : Set V} (op : IsOpen U)
    {u : V → ℝ} (smooth : ContDiffOn ℝ ∞ u U) :
    ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun x => u (toEuclidean (E := E) (extChartAt I α x)))
      ((chartAt H α).source ∩
        (fun x => toEuclidean (E := E) (extChartAt I α x)) ⁻¹' U) := by
  intro x hx
  have su := (smooth.contDiffAt (op.mem_nhds hx.2)).contMDiffAt
  have coordinates : ContMDiffAt I 𝓘(ℝ, V) ∞
      (fun z => toEuclidean (E := E) (extChartAt I α z)) x :=
    ((toEuclidean (E := E)).contDiff.contMDiff (n := ∞)).contMDiffAt.comp x
      (contMDiffAt_extChartAt' hx.1)
  exact (su.comp x coordinates).contMDiffWithinAt

/-- The native compact-test formula localizes to the actual smooth lift.
The physical Jacobian J and the identical coefficient J g⁻¹ are both retained. -/
theorem local_metric_chart_divergence
    (g : SmoothRiemannianMetric I M) (α : M) {U : Set V} (op : IsOpen U)
    (inside : U ⊆ chartTargetEuclid (I := I) α) {u : V → ℝ}
    (smooth : ContDiffOn ℝ ∞ u U) {y : V} (hy : y ∈ U) :
    densityOnEuclid (I := I) g α y *
      laplacian (LeviCivita g) g
        (fun x => u (toEuclidean (E := E) (extChartAt I α x)))
        ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
      ∑ i : Fin (Module.finrank ℝ E), fderiv ℝ
        (fun z => DeGiorgi.matMulE
          (Matrix.of (fun i j => weightedInvGramOnEuclid (I := I) g α i j z))
          (DeGiorgi.smoothGradField u z) i) y (EuclideanSpace.single i 1) := by
  obtain ⟨ψ, sψ, compact, support, equal⟩ := compact_smooth_germ op smooth hy
  let x := (extChartAt I α).symm ((toEuclidean (E := E)).symm y)
  have target := toEuclidean_symm_mem_target (I := I) (inside hy)
  have source : x ∈ (chartAt H α).source := by
    simpa only [x, extChartAt_source] using (extChartAt I α).map_target target
  have coordinates : toEuclidean (E := E) (extChartAt I α x) = y := by
    rw [(extChartAt I α).right_inv target]
    exact (toEuclidean (E := E)).apply_symm_apply y
  have hψ := chartTestPullback_contMDiff (I := I) α sψ compact (support.trans inside)
  have native := laplacian_chart_divergence (I := I) g α sψ compact
    (support.trans inside) (inside hy)
  have continuousCoordinates : ContinuousAt
      (fun z => toEuclidean (E := E) (extChartAt I α z)) x :=
    (toEuclidean (E := E)).continuousAt.comp
      (mdifferentiableAt_extChartAt (I := I) source).continuousAt
  have limit : Tendsto (fun z => toEuclidean (E := E) (extChartAt I α z))
      (𝓝 x) (𝓝 y) := by
    rw [← coordinates]
    exact continuousCoordinates.tendsto
  have localSmooth := (local_coordinate_lift_contMDiffOn α op smooth).contMDiffAt
    (show (chartAt H α).source ∩
      (fun z => toEuclidean (E := E) (extChartAt I α z)) ⁻¹' U ∈ 𝓝 x from
      inter_mem ((chartAt H α).open_source.mem_nhds source)
        (limit.eventually (op.mem_nhds hy)))
  have germ : chartTestPullback (I := I) α ψ =ᶠ[𝓝 x]
      (fun z => u (toEuclidean (E := E) (extChartAt I α z))) := by
    filter_upwards [equal.comp_tendsto limit,
      (chartAt H α).open_source.mem_nhds source] with z hz hzSource
    rw [chartTestPullback_apply_of_mem α ψ hzSource]
    exact hz
  have sameLaplacian := laplacian_congr_of_eventuallyEq (LeviCivita g) g
    hψ.contMDiffAt localSmooth germ
  rw [← laplacian_levi_eq g hψ x, sameLaplacian] at native
  refine native.trans ?_
  apply Finset.sum_congr rfl
  intro i _
  have flux : laplacianChartTestFlux (I := I) g α ψ i =ᶠ[𝓝 y]
      (fun z => DeGiorgi.matMulE
        (Matrix.of (fun i j => weightedInvGramOnEuclid (I := I) g α i j z))
        (DeGiorgi.smoothGradField u z) i) := by
    filter_upwards [equal.fderiv (𝕜 := ℝ)] with z hz
    change (∑ j, weightedInvGramOnEuclid (I := I) g α i j z *
      fderiv ℝ ψ z (EuclideanSpace.single j 1)) =
      ∑ j, weightedInvGramOnEuclid (I := I) g α i j z *
        fderiv ℝ u z (EuclideanSpace.single j 1)
    rw [hz]
  exact congrArg (fun L : V →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) flux.fderiv_eq

/-- The SAME produced Euclidean Poisson lift therefore solves the literal
intrinsic trace equation; division uses its actual positive chart density. -/
theorem metric_poisson_lift_intrinsic_trace
    (g : SmoothRiemannianMetric I M) (α : M) (τ : ℝ)
    {U : Set V} (op : IsOpen U) (inside : U ⊆ chartTargetEuclid (I := I) α)
    {v : V → ℝ} (smooth : ContDiffOn ℝ ∞ v U)
    (poisson : ∀ y ∈ U, (∑ i : Fin (Module.finrank ℝ E), fderiv ℝ
      (fun z => DeGiorgi.matMulE
        (Matrix.of (fun i j => weightedInvGramOnEuclid (I := I) g α i j z))
        (DeGiorgi.smoothGradField v z) i) y (EuclideanSpace.single i 1)) =
      densityOnEuclid (I := I) g α y * ((Module.finrank ℝ E : ℝ) / (2 * τ) -
        metricScalarAt g ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)))) :
    ∀ y ∈ U, laplacian (LeviCivita g) g
      (fun x => v (toEuclidean (E := E) (extChartAt I α x)))
      ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) =
      (Module.finrank ℝ E : ℝ) / (2 * τ) -
        metricScalarAt g ((extChartAt I α).symm ((toEuclidean (E := E)).symm y)) := by
  intro y hy
  have identity := local_metric_chart_divergence g α op inside smooth hy
  rw [poisson y hy] at identity
  exact mul_left_cancel₀ (ne_of_gt (densityOnEuclid_pos (I := I) g α (inside hy))) identity

end RicciFlow.VolumeDichotomy.Closing
