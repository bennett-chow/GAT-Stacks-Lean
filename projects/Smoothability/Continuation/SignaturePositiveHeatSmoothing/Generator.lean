import Continuation.SignatureHeatEquation.Native

/-! The original Hodge generator of a positive-time heat image is a positive-time heat image. -/
noncomputable section

open DifferentialGeometry DifferentialGeometry.Analysis.Parabolic
open scoped Manifold ContDiff

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

/-- Time splitting of the positive-time derivative, on the actual alternating two-form L². -/
theorem twoFormHeatSemigroupDeriv_add (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s)
    (f : (tensorL2AlternatingProjection g 2).range) :
    twoFormHeatSemigroupDeriv g o (t + s) (add_pos_of_pos_of_nonneg ht hs) f =
      twoFormHeatSemigroup g o s (twoFormHeatSemigroupDeriv g o t ht f) :=
  abstractSpectralSemigroupDeriv_add (twoFormCurvatureShiftedResolventEigenbasis g)
    (lam := fun i => (i.1 : ℝ)⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))
    (fun i => twoFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg g o i.1.property)
    ht hs f

/-- Applying the native closed Hodge operator to heat at t gives heat at t/2 on the
negative derivative at t/2, for arbitrary L² input. -/
theorem hodgeLaplacianTwoFormL2_heatSemigroup_half (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) {t : ℝ} (ht : 0 < t)
    (f : (tensorL2AlternatingProjection g 2).range) :
    hodgeLaplacianTwoFormL2 g ⟨twoFormHeatSemigroup g o t f,
      twoFormHeatSemigroup_mem_hodgeLaplacianTwoFormL2_domain g o ht f⟩ =
      twoFormHeatSemigroup g o (t / 2)
        (-twoFormHeatSemigroupDeriv g o (t / 2) (half_pos ht) f) := by
  have h := twoFormHeatSemigroupDeriv_add g o (half_pos ht) (half_pos ht).le f
  rw [hodgeLaplacianTwoFormL2_heatSemigroup g o ht f, map_neg]
  exact congrArg Neg.neg (by simpa only [add_halves] using h)

end IndexTheory.Analysis
