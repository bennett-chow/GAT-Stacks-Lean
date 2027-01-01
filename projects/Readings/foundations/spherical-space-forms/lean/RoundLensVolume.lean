/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import LensSpaceAction
import RoundSphericalQuotientVolume

/-! # Volume of the round lens space L(m,1) -/

noncomputable section
set_option autoImplicit false
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Integral.Measure
open MeasureTheory Set Module
open scoped Manifold

namespace DifferentialGeometry.Topology

private instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩

/-- The quotient by simultaneous scalar multiplication on the two complex lines
has total Riemannian volume equal to the radius-a sphere volume divided by m. -/
theorem real_volume_lens_space (m : ℕ) [NeZero m] {a : ℝ} (ha : 0 < a) :
    let D := roundSphereQuotientOfSphericalSpaceFormGroup (lensSpaceGroup m)
    (riemannianVolumeMeasure (𝓡 3) D.Q (scaleMetric (a ^ 2) (sq_pos_of_pos ha) D.gQuot)).real
      univ = 2 * Real.pi ^ 2 * a ^ 3 / m := by
  let D := roundSphereQuotientOfSphericalSpaceFormGroup (lensSpaceGroup m)
  have hcard : Nat.card D.Γ = m := lensSpaceGroup_card m
  simpa only [hcard] using D.real_volume_radius_three ha

end DifferentialGeometry.Topology
