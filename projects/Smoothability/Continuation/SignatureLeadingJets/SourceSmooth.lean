import Continuation.SignatureLeadingJets.Potential
import Continuation.SignatureLeadingJets.Regularity

/-! # Smoothness of the actual first radial transport source

For the Laplace-type operator `-tr ∇² + K`, the first transport source is
`tr ∇² U₀ - K U₀`. The following local regularity result concerns that actual
source and does not assert existence of a heat kernel or a remainder estimate.
-/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Variation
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

/-- The negative Laplace-type two-form operator applied to the leading coefficient is smooth
on one open neighborhood for every initial two-form. -/
theorem radialHeatLeadingSection_laplacian_sub_potential_contMDiffOn
    (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ radialTransportSectionDomain g p ∧
      ∀ a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ,
        ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
          (fun y => (⟨y,
            rawBundleConnLap g ((LeviCivita g).alternating 2)
              (radialHeatLeadingSection g p a) y -
            metricTwoFormCurvaturePotential g y (radialHeatLeadingSection g p a y)⟩ :
            TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
              (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) U := by
  obtain ⟨U, ho, hp, hD, hs⟩ := radialHeatLeadingSection_contMDiffOn g p
  refine ⟨U, ho, hp, hD, ?_⟩
  intro a
  exact (contMDiffOn_rawBundleConnLap g ((LeviCivita g).alternating 2)
    inferInstance ho (hs 2 a)).sub_section
      ((metricTwoFormCurvaturePotential g).contMDiff.contMDiffOn.clm_bundle_apply (hs 2 a))

end IndexTheory
