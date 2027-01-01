import Continuation.SignatureHarmonicClasses.Involution
import Continuation.SignatureHarmonicClasses.Pairing
import Continuation.SignatureHarmonicClasses.Finite

/-! # Inertia of the actual harmonic two-form pairing -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm Module.End
open scoped Manifold ContDiff

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M]

private def harmonicPairing (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :=
  (deRhamTwoFormPairing g o).compl₁₂
    (harmonicTwoFormToDeRham g o) (harmonicTwoFormToDeRham g o)

private theorem harmonicPairing_star_posDef (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    (LinearMap.BilinMap.toQuadraticMap ((harmonicPairing g o).compl₂
      (metricHodgeStarHarmonicTwoForm g o).toLinearMap)).PosDef := by
  intro α hα
  change 0 < deRhamTwoFormPairing g o (harmonicTwoFormToDeRham g o α)
    (harmonicTwoFormToDeRham g o (metricHodgeStarHarmonicTwoForm g o α))
  rw [deRhamTwoFormPairing_harmonic_star]
  apply lt_of_le_of_ne (metricFormL2Inner_self_nonneg g (α : DifferentialForm I M 2))
  intro h
  exact hα (Subtype.ext ((metricFormL2Inner_self_eq_zero g _).mp h.symm))

private theorem harmonicPairing_star_twice (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    ((harmonicPairing g o).compl₂ (metricHodgeStarHarmonicTwoForm g o).toLinearMap).compl₂
      (metricHodgeStarHarmonicTwoForm g o).toLinearMap = harmonicPairing g o := by
  ext α β
  change harmonicPairing g o α
    (metricHodgeStarHarmonicTwoForm g o (metricHodgeStarHarmonicTwoForm g o β)) = _
  rw [metricHodgeStarHarmonicTwoForm_apply_twice]

/-- The positive index of the actual harmonic wedge pairing is the dimension
of the self-dual harmonic space. Finite dimension follows from compactness. -/
theorem harmonicTwoFormPairing_sigPos (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    sigPos (LinearMap.BilinMap.toQuadraticMap
      ((deRhamTwoFormPairing g o).compl₁₂
        (harmonicTwoFormToDeRham g o) (harmonicTwoFormToDeRham g o))) =
      Module.finrank ℝ (eigenspace (metricHodgeStarHarmonicTwoForm g o).toLinearMap 1) := by
  let : FiniteDimensional ℝ (metricHodgeLaplacianTwoForm g o).ker :=
    metricHodgeLaplacianTwoForm_ker_finiteDimensional g o
  have h := LinearMap.sigPos_bilin_comp_of_involutive
    ((harmonicPairing g o).compl₂ (metricHodgeStarHarmonicTwoForm g o).toLinearMap)
    (harmonicPairing_star_posDef g o) (metricHodgeStarHarmonicTwoForm g o).toLinearMap
    (metricHodgeStarHarmonicTwoForm_apply_twice g o)
  rw [harmonicPairing_star_twice] at h
  exact h

/-- The negative index of the actual harmonic wedge pairing is the dimension
of the anti-self-dual harmonic space. -/
theorem harmonicTwoFormPairing_sigNeg (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    sigNeg (LinearMap.BilinMap.toQuadraticMap
      ((deRhamTwoFormPairing g o).compl₁₂
        (harmonicTwoFormToDeRham g o) (harmonicTwoFormToDeRham g o))) =
      Module.finrank ℝ (eigenspace (metricHodgeStarHarmonicTwoForm g o).toLinearMap (-1)) := by
  let : FiniteDimensional ℝ (metricHodgeLaplacianTwoForm g o).ker :=
    metricHodgeLaplacianTwoForm_ker_finiteDimensional g o
  have h := LinearMap.sigNeg_bilin_comp_of_involutive
    ((harmonicPairing g o).compl₂ (metricHodgeStarHarmonicTwoForm g o).toLinearMap)
    (harmonicPairing_star_posDef g o) (metricHodgeStarHarmonicTwoForm g o).toLinearMap
    (metricHodgeStarHarmonicTwoForm_apply_twice g o)
  rw [harmonicPairing_star_twice] at h
  exact h

/-- The signature of the actual harmonic pairing is the finite-dimensional
trace of its Hodge star. This does not identify singular cohomology. -/
theorem harmonicTwoFormPairing_signature_eq_trace (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    (sigPos (LinearMap.BilinMap.toQuadraticMap
      ((deRhamTwoFormPairing g o).compl₁₂
        (harmonicTwoFormToDeRham g o) (harmonicTwoFormToDeRham g o))) : ℝ) -
    (sigNeg (LinearMap.BilinMap.toQuadraticMap
      ((deRhamTwoFormPairing g o).compl₁₂
        (harmonicTwoFormToDeRham g o) (harmonicTwoFormToDeRham g o))) : ℝ) =
      LinearMap.trace ℝ (metricHodgeLaplacianTwoForm g o).ker
        (metricHodgeStarHarmonicTwoForm g o).toLinearMap := by
  let : FiniteDimensional ℝ (metricHodgeLaplacianTwoForm g o).ker :=
    metricHodgeLaplacianTwoForm_ker_finiteDimensional g o
  rw [harmonicTwoFormPairing_sigPos, harmonicTwoFormPairing_sigNeg,
    LinearMap.trace_of_involutive (metricHodgeStarHarmonicTwoForm g o).toLinearMap
      (metricHodgeStarHarmonicTwoForm_apply_twice g o)]

end IndexTheory
