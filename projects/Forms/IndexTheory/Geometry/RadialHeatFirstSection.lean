import IndexTheory.Geometry.RadialHeatSourceCoordinates
import IndexTheory.Connection.RadialAlternatingVariableTransport
import DifferentialGeometry.Analysis.Integration.RadialIntegralSmoothness

/-! # The actual first radial heat coefficient on two-forms

The first coefficient is constructed by integrating the actual negative
Laplace-type operator applied to the leading coefficient and transporting the
result out from the fixed center. Regularity is local in the second variable.
-/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Integral
open scoped Manifold ContDiff Topology

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- The first coefficient of the radial heat transport recursion for the actual
two-form operator `-tr ∇² + K`. -/
def radialHeatFirstSection (g : SmoothRiemannianMetric I M) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ := fun y =>
  (Real.sqrt (normalJacobian g p (normalChartAt g p y)))⁻¹ •
    radialTransportAlternatingSection g p
      (radialIntegral 0 (fun v : E =>
        Real.sqrt (normalJacobian g p v) •
          (show TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ from
            (rawBundleConnLap g ((LeviCivita g).alternating 2)
                (radialHeatLeadingSection g p a) (expMap g p (show TangentSpace I p from v)) -
              metricTwoFormCurvaturePotential g (expMap g p (show TangentSpace I p from v))
                (radialHeatLeadingSection g p a (expMap g p (show TangentSpace I p from v)))).compContinuousLinearMap
                (radialTransportLinearMapAt g p (expMap g p (show TangentSpace I p from v))).toContinuousLinearMap)) (normalChartAt g p y)) y

/-- The first coefficient at the center is the actual endomorphism `s/6 - K`. -/
@[simp] theorem radialHeatFirstSection_center
    (g : SmoothRiemannianMetric I M) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    radialHeatFirstSection g p a p =
      ((1 / 6 : ℝ) * metricScalarAt g p) • a - metricTwoFormCurvaturePotential g p a := by
  have hT : (radialTransportLinearMapAt g p p).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (TangentSpace I p) := by
    ext v
    exact radialTransportSection_center g p v (0 : TangentSpace I p)
      (by simpa only [norm_zero] using radialRadius_pos g p)
  simp only [radialHeatFirstSection, normalChartAt_centre, radialIntegral_zero,
    normalJacobian_zero, Real.sqrt_one, inv_one, one_smul, zero_add,
    Nat.cast_one, radialTransportAlternatingSection_center]
  erw [expMap_zero, rawBundleConnLap_radialHeatLeadingSection_center,
    radialHeatLeadingSection_center, hT, ContinuousAlternatingMap.compContinuousLinearMap_id]

/-- One open neighborhood of the center supports smoothness of the actual first
coefficient for every initial two-form. -/
theorem radialHeatFirstSection_contMDiffOn
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ radialTransportSectionDomain g p ∧
      ∀ a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ,
        ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
          (fun y => (⟨y, radialHeatFirstSection g p a y⟩ :
            TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
              (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) U := by
  obtain ⟨r, hr, hle, hF⟩ := radialHeatLeadingSection_weighted_source_contDiffOn g p
  obtain ⟨U, hU, hpU, hD, hT⟩ := radialTransportAlternatingSection_contMDiffOn_variable g p
  let V := (normalChartAt g p).source ∩ (normalChartAt g p) ⁻¹' Metric.ball (0 : E) r
  have hV : IsOpen V :=
    (normalChartAt_contMDiffOn g p).continuousOn.isOpen_inter_preimage
      (normalChartAt g p).open_source Metric.isOpen_ball
  have hpV : p ∈ V := by
    refine ⟨normalChartAt_source g p, ?_⟩
    change normalChartAt g p p ∈ Metric.ball (0 : E) r
    rw [normalChartAt_centre]
    exact Metric.mem_ball_self hr
  have hchart : ContMDiffOn I 𝓘(ℝ, E) ∞ (normalChartAt g p) V := by
    apply (normal_chart_at_cont_mdiff_on_infty g p).mono
    intro q hq
    refine ⟨normalChartAt g p q, Metric.ball_subset_ball hle hq.2, ?_⟩
    exact (normalChartAt_symm_apply g p ((normalChartAt g p).map_source hq.1)).symm.trans
      ((normalChartAt g p).left_inv hq.1)
  have hj : ContMDiffOn I 𝓘(ℝ, ℝ) ∞
      (fun y => (Real.sqrt (normalJacobian g p (normalChartAt g p y)))⁻¹) V :=
    (contMDiffOn_normalJacobian_inv_sqrt g p).mono
      (fun y hy => ⟨hy.1, Metric.ball_subset_ball hle hy.2⟩)
  refine ⟨U ∩ V, hU.inter hV, ⟨hpU, hpV⟩, fun y hy => hD hy.1, ?_⟩
  intro a
  have hA := contDiffOn_radialIntegral ⊤ 0 Metric.isOpen_ball
    ((convex_ball (0 : E) r).starConvex (Metric.mem_ball_self hr)) (hF a)
  have hAc := hA.contMDiffOn.comp hchart (fun y hy => hy.2)
  exact (hj.mono inter_subset_right).smul_section (hT 2 _ V hAc)

end IndexTheory
