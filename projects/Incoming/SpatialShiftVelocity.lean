/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import SpatialTrackingInputs
import SpatialPositiveShift

/-! # Shifted velocity in the same Kähler form -/

noncomputable section

open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.PDE.RicciFlow
open ComplexManifold ComplexManifold.PotentialCurrent FCapacityCanonicalApproximation
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℂ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "Form₂" => DifferentialForm I G 2
local notation "Sc" => C^∞⟮I, G; ℝ⟯
local notation "J" => canonicalRealTangentJ (E := E) (M := G)

variable [T2Space G] [CompactSpace G]

open private support_trace_eq from RicciFlow.Geometry.Flow.RicciFlow.NativeSupportGain

/-- The same smooth scalar solves both the physical equation and
the velocity trace equation. The metric is built from Ω itself. -/
theorem spatial_shift_velocity [Nontrivial E] (Ω : Form₂) : SpatialShiftVelocity Ω := by
  intro ho hp hc g l hl z
  let : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  have : NeZero (Module.finrank ℝ E) := ⟨(Module.finrank_pos (R := ℝ) (M := E)).ne'⟩
  obtain ⟨w,he⟩ := spatial_positive_shift g l hl z
  refine ⟨w, he, ?_⟩
  have hg : CanonicalKahler.Hermitian g :=
    metricOfPositiveReal11Form_J_isometry J Ω canonicalRealTangentJ_sq ho hp
  have hform : canonicalFundamentalForm g = Ω :=
    (canonicalFundamentalForm_unique g hg Ω
      (metricOfPositiveReal11Form_inverse_form J Ω canonicalRealTangentJ_sq ho hp)).symm
  have hd : DifferentialForm.exteriorDerivative (canonicalDC w) =
      manifoldDdc J w w.contMDiff := by
    unfold manifoldDdc
    rw [eq_manifoldDc_of_apply J w.contMDiff (canonicalDC_apply w)]
  intro x
  have htr := support_trace_eq g hg _ (isReal11_manifoldDdc w.contMDiff) x
  rw [hform] at htr
  have h := covariantLaplacian_canonicalDC g hg (hform.symm ▸ hc) w x
  have hΔ : laplacian (LeviCivita g) g w x = ΔG g w x := laplacian_levi_eq g w.contMDiff x
  rw [hΔ, he, hd, ← htr] at h
  linarith only [h]


end MMPCheck.Projective
end
