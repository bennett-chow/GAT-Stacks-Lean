import IndexTheory.Hodge.HarmonicTwoFormRepresentatives
import IndexTheory.Hodge.HarmonicTwoFormInertia
import IndexTheory.Topology.DeRhamTwoFormPairingInvariance

/-! # The de Rham signature from actual harmonic representatives

These statements concern the existing de Rham cohomology. Comparison with the
independently defined singular intersection pairing is a separate theorem.
-/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm Module.End
open scoped Manifold ContDiff

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]

/-- The existing second de Rham cohomology of a closed oriented four-manifold
is finite-dimensional, using the produced harmonic representatives. -/
theorem deRhamCohomology_two_finiteDimensional (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    FiniteDimensional ℝ (deRhamCohomology (IM := I) (M := M) 2) := by
  let : FiniteDimensional ℝ (metricHodgeLaplacianTwoForm g o).ker :=
    metricHodgeLaplacianTwoForm_ker_finiteDimensional g o
  exact FiniteDimensional.of_injective (harmonicTwoFormDeRhamEquiv g o).symm.toLinearMap
    (harmonicTwoFormDeRhamEquiv g o).symm.injective

/-- The actual de Rham wedge pairing is nondegenerate. -/
theorem deRhamTwoFormPairing_nondegenerate (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) : (deRhamTwoFormPairing g o).Nondegenerate := by
  constructor
  · intro a ha
    obtain ⟨h, rfl⟩ := harmonicTwoFormToDeRham_surjective g o a
    have hh : h = 0 := (deRhamTwoFormPairing_harmonic_nondegenerate g o).1 h
      (fun j => ha (harmonicTwoFormToDeRham g o j))
    rw [hh, map_zero]
  · intro a ha
    obtain ⟨h, rfl⟩ := harmonicTwoFormToDeRham_surjective g o a
    have hh : h = 0 := (deRhamTwoFormPairing_harmonic_nondegenerate g o).2 h
      (fun j => ha (harmonicTwoFormToDeRham g o j))
    rw [hh, map_zero]

private def harmonicDeRhamPairingIsometry (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    QuadraticMap.IsometryEquiv
      (LinearMap.BilinMap.toQuadraticMap ((deRhamTwoFormPairing g o).compl₁₂
        (harmonicTwoFormToDeRham g o) (harmonicTwoFormToDeRham g o)))
      (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) where
  toLinearEquiv := harmonicTwoFormDeRhamEquiv g o
  map_app' := by intro h; rfl

/-- The positive index of the de Rham pairing is the dimension of the
self-dual harmonic two-forms. -/
theorem deRhamTwoFormPairing_sigPos (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    sigPos (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) =
      Module.finrank ℝ (eigenspace (metricHodgeStarHarmonicTwoForm g o).toLinearMap 1) := by
  have h := QuadraticMap.Equivalent.sigPos_eq ⟨harmonicDeRhamPairingIsometry g o⟩
  rw [← h]
  exact harmonicTwoFormPairing_sigPos g o

/-- The negative index of the de Rham pairing is the dimension of the
anti-self-dual harmonic two-forms. -/
theorem deRhamTwoFormPairing_sigNeg (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    sigNeg (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) =
      Module.finrank ℝ (eigenspace (metricHodgeStarHarmonicTwoForm g o).toLinearMap (-1)) := by
  have h := QuadraticMap.Equivalent.sigNeg_eq ⟨harmonicDeRhamPairingIsometry g o⟩
  rw [← h]
  exact harmonicTwoFormPairing_sigNeg g o

/-- The signature of the actual de Rham pairing is the finite harmonic star
trace. The singular-cohomology comparison is not part of this identity. -/
theorem deRhamTwoFormPairing_signature_eq_trace (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    (sigPos (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) -
      (sigNeg (LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o)) : ℝ) =
      LinearMap.trace ℝ (metricHodgeLaplacianTwoForm g o).ker
        (metricHodgeStarHarmonicTwoForm g o).toLinearMap := by
  let : FiniteDimensional ℝ (metricHodgeLaplacianTwoForm g o).ker :=
    metricHodgeLaplacianTwoForm_ker_finiteDimensional g o
  rw [deRhamTwoFormPairing_sigPos, deRhamTwoFormPairing_sigNeg,
    LinearMap.trace_of_involutive (metricHodgeStarHarmonicTwoForm g o).toLinearMap
      (metricHodgeStarHarmonicTwoForm_apply_twice g o)]

end IndexTheory
