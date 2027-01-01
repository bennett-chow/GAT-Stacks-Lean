import Continuation.SignatureLeadingJets.All
import Continuation.SignatureRadialAlternating.Pullback

/-! # The first radial transport source in normal coordinates

The actual first source, pulled back by radial parallel transport and weighted
by the square root of the normal Jacobian, is smooth on a positive tangent ball.
This supplies local data for transport integration, not a heat remainder.
-/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Manifold ContDiff Topology

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- The actual weighted first transport source is smooth on one positive normal
ball, with the radius independent of the initial two-form. -/
theorem radialHeatLeadingSection_weighted_source_contDiffOn
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r : ℝ, 0 < r ∧ r ≤ expMapC2Radius g p ∧
      ∀ a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ,
        ContDiffOn ℝ ∞ (fun v : E =>
          Real.sqrt (normalJacobian g p v) •
            (show TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ from
              (rawBundleConnLap g ((LeviCivita g).alternating 2)
                  (radialHeatLeadingSection g p a) (expMap g p v) -
                metricTwoFormCurvaturePotential g (expMap g p v)
                  (radialHeatLeadingSection g p a (expMap g p v))).compContinuousLinearMap
                (radialTransportLinearMapAt g p (expMap g p v)).toContinuousLinearMap))
          (Metric.ball 0 r) := by
  obtain ⟨U, hU, hpU, _, hT⟩ := radialTransportAlternatingPullback_contMDiffOn g p
  obtain ⟨V, hV, hpV, _, hS⟩ :=
    radialHeatLeadingSection_laplacian_sub_potential_contMDiffOn g p
  have he0 := expMap_contMDiffAt_infty_of_norm_lt_radius g p
    (show ‖(0 : E)‖ < expMapC2Radius g p by simpa using expMapC2Radius_pos g p)
  have hn : (fun v : E => expMap g p v) ⁻¹' (U ∩ V) ∈ 𝓝 (0 : E) :=
    he0.continuousAt.preimage_mem_nhds ((hU.inter hV).mem_nhds
      (by
        change expMap g p (0 : TangentSpace I p) ∈ U ∩ V
        rw [expMap_zero]
        exact ⟨hpU, hpV⟩))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  let ρ := min r (expMapC2Radius g p)
  have hρ : 0 < ρ := lt_min hr (expMapC2Radius_pos g p)
  have hle : ρ ≤ expMapC2Radius g p := min_le_right _ _
  have hsmall {v : E} (hv : v ∈ Metric.ball 0 ρ) : ‖v‖ < expMapC2Radius g p :=
    lt_of_lt_of_le (by simpa using hv) hle
  have hmap : MapsTo (fun v : E => expMap g p v) (Metric.ball 0 ρ) (U ∩ V) :=
    fun v hv => hball (Metric.ball_subset_ball (min_le_left _ _) hv)
  refine ⟨ρ, hρ, hle, ?_⟩
  intro a
  have hpull := hT 2 _ V (hS a)
  have hcomp := hpull.comp
    (fun v hv => (expMap_contMDiffAt_infty_of_norm_lt_radius g p (hsmall hv)).contMDiffWithinAt)
    hmap
  have hJ : ContDiffOn ℝ ∞ (fun v => Real.sqrt (normalJacobian g p v))
      (Metric.ball (0 : E) ρ) :=
    ((contDiffOn_normalJacobian g p).mono (Metric.ball_subset_ball hle)).sqrt
      (fun v hv => (normalJacobian_pos g p
        (mem_expMapDiffeo_source_of_norm_lt_radius g p (hsmall hv))).ne')
  exact hJ.smul hcomp.contDiffOn

end IndexTheory
