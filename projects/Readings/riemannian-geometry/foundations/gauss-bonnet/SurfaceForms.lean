import EvenFrames

/-! The rank two specialization of Chern's theorem. All forms here come from the metric.
The lesson identifies their components in a positive orthonormal frame. -/

noncomputable section
open Bundle Manifold Set Metric Module MeasureTheory
open scoped Manifold ContDiff Topology BigOperators Real
open DifferentialGeometry DifferentialGeometry.MetricUnitTangent
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
namespace IndexTheory.EvenRank
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [T2Space M]
private local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨by simp⟩
variable (g : SmoothRiemannianMetric (𝓡 2) M) (o : ManifoldOrientation (𝓡 2) M 2)

/-- The unnormalized Gaussian curvature two-form, defined by a single curvature contraction. -/
def surfaceCurvature : DifferentialForm (𝓡 2) M 2 :=
  (1 / 2 : ℝ) • MultilinearSection.alternatization (pairedVolume g o 0 1)

/-- The Euler normalization for one curvature pair. -/
theorem euler_surface : euler 1 g o = (2 * π)⁻¹ • surfaceCurvature g o := by
  unfold euler surfaceCurvature
  rw [coefficient_last, smul_smul]
  congr 1
  norm_num [Nat.factorial]
  ring

/-- In dimension two only the tautological direction and its derivative occur. -/
theorem angular_surface :
    angular (n := 1) 1 g o = (2 * π)⁻¹ • AngularForm.leadingNumerator g o := by
  rw [angular, Finset.sum_range_one, numerator_zero]
  norm_num [coefficient, Nat.doubleFactorial]

/-- The curvature integral for closed oriented surfaces, with rational Euler characteristic. -/
theorem surface_closed [CompactSpace M] :
    integralTopForm g o (surfaceCurvature g o) =
      2 * π * (Homology.eulerChar ℚ (TopCat.of M) : ℝ) := by
  have h := (moving_frames_closed (n := 1) (m := 1) rfl g o).2
  rw [euler_surface, integralTopForm_smul] at h
  rw [← h, ← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * π ≠ 0), one_mul]

/-- The smooth-boundary formula in terms of the curvature form and the pullback of
the angular numerator by the outward normal. No formula for either integral is assumed. -/
theorem surface_domain [SigmaCompactSpace M] {K : Set M}
    (C : Topology.SmoothBoundaryAtlas (𝓡 2) 2 K) (hK : IsCompact K) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    integralTopFormOn g o (surfaceCurvature g o) K +
      integralTopForm (inducedMetric (C.inducedMetric g))
        (boundaryOrientation (C.inducedMetric g) (C.orientation o))
        (DifferentialForm.pullback (C.outwardUnitNormalMap g)
          (C.outwardUnitNormalMap g).contMDiff (AngularForm.leadingNumerator g o)) =
      2 * π * (Homology.eulerChar ℚ (TopCat.of K) : ℝ) := by
  let := C.toChartedSpace
  let := C.isManifold
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have h := (moving_frames_domain (n := 1) (m := 1) rfl C hK g o).2
  have hs : integralTopFormOn g o (euler 1 g o) K =
      (2 * π)⁻¹ * integralTopFormOn g o (surfaceCurvature g o) K := by
    rw [euler_surface]
    simp [integralTopFormOn, integral_const_mul]
  rw [hs, angular_surface, DifferentialForm.pullback_smul, integralTopForm_smul,
    ← mul_add] at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ (by positivity : 2 * π ≠ 0), one_mul]

end IndexTheory.EvenRank
