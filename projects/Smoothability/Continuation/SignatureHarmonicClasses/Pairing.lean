import Continuation.SignatureHarmonicClasses.WedgePairing
import Continuation.SignatureHarmonicClasses.Classes
import Continuation.SignatureHarmonicClasses.Star

/-! # The de Rham pairing on harmonic two-forms -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M]

/-- On actual harmonic forms, the de Rham wedge pairing is the metric pairing
with Hodge star, with the canonical exterior normalization. -/
theorem deRhamTwoFormPairing_harmonic
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α β : (metricHodgeLaplacianTwoForm g o).ker) :
    deRhamTwoFormPairing g o (harmonicTwoFormToDeRham g o α)
        (harmonicTwoFormToDeRham g o β) =
      metricFormL2Inner g (α : DifferentialForm I M 2) (metricHodgeStarTwoForm g o β) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  have hα := ((metricHodgeLaplacianTwoForm_eq_zero_iff g o α).mp α.property).1
  have hβ := ((metricHodgeLaplacianTwoForm_eq_zero_iff g o β).mp β.property).1
  change deRhamTwoFormPairing g o (closedFormToDeRham 2 ⟨α, hα⟩)
    (closedFormToDeRham 2 ⟨β, hβ⟩) = _
  rw [deRhamTwoFormPairing_closed, integralTopForm_wedge_twoForm]

/-- Pairing a harmonic class with the class of a starred harmonic form recovers
the positive metric pairing. -/
theorem deRhamTwoFormPairing_harmonic_star
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α β : (metricHodgeLaplacianTwoForm g o).ker) :
    deRhamTwoFormPairing g o (harmonicTwoFormToDeRham g o α)
        (harmonicTwoFormToDeRham g o (metricHodgeStarHarmonicTwoForm g o β)) =
      metricFormL2Inner g (α : DifferentialForm I M 2) (β : DifferentialForm I M 2) := by
  rw [deRhamTwoFormPairing_harmonic, metricHodgeStarHarmonicTwoForm_coe,
    metricHodgeStarTwoForm_apply_twice]

/-- The pairing restricted to the actual harmonic forms is nondegenerate.
This does not assume that every cohomology class has a harmonic representative. -/
theorem deRhamTwoFormPairing_harmonic_nondegenerate
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    ((deRhamTwoFormPairing g o).compl₁₂
      (harmonicTwoFormToDeRham g o) (harmonicTwoFormToDeRham g o)).Nondegenerate := by
  constructor
  · intro α hα
    have h := hα (metricHodgeStarHarmonicTwoForm g o α)
    change deRhamTwoFormPairing g o (harmonicTwoFormToDeRham g o α)
      (harmonicTwoFormToDeRham g o (metricHodgeStarHarmonicTwoForm g o α)) = 0 at h
    rw [deRhamTwoFormPairing_harmonic_star] at h
    exact Subtype.ext ((metricFormL2Inner_self_eq_zero g _).mp h)
  · intro α hα
    have h := hα (metricHodgeStarHarmonicTwoForm g o α)
    change deRhamTwoFormPairing g o
      (harmonicTwoFormToDeRham g o (metricHodgeStarHarmonicTwoForm g o α))
      (harmonicTwoFormToDeRham g o α) = 0 at h
    rw [deRhamTwoFormPairing_symm, deRhamTwoFormPairing_harmonic_star] at h
    exact Subtype.ext ((metricFormL2Inner_self_eq_zero g _).mp h)

private theorem harmonic_norm_pos
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : (metricHodgeLaplacianTwoForm g o).ker) (hα : α ≠ 0) :
    0 < metricFormL2Inner g (α : DifferentialForm I M 2) (α : DifferentialForm I M 2) := by
  apply lt_of_le_of_ne (metricFormL2Inner_self_nonneg g (α : DifferentialForm I M 2))
  intro h
  exact hα (Subtype.ext ((metricFormL2Inner_self_eq_zero g _).mp h.symm))

/-- Nonzero self-dual harmonic classes have positive self-pairing. -/
theorem deRhamTwoFormPairing_pos_of_selfDual
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : (metricHodgeLaplacianTwoForm g o).ker) (hα : α ≠ 0)
    (hstar : metricHodgeStarHarmonicTwoForm g o α = α) :
    0 < deRhamTwoFormPairing g o (harmonicTwoFormToDeRham g o α)
      (harmonicTwoFormToDeRham g o α) := by
  have hs := congrArg (fun h : (metricHodgeLaplacianTwoForm g o).ker =>
    (h : DifferentialForm I M 2)) hstar
  rw [metricHodgeStarHarmonicTwoForm_coe] at hs
  rw [deRhamTwoFormPairing_harmonic, hs]
  exact harmonic_norm_pos g o α hα

/-- Nonzero anti-self-dual harmonic classes have negative self-pairing. -/
theorem deRhamTwoFormPairing_neg_of_antiSelfDual
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : (metricHodgeLaplacianTwoForm g o).ker) (hα : α ≠ 0)
    (hstar : metricHodgeStarHarmonicTwoForm g o α = -α) :
    deRhamTwoFormPairing g o (harmonicTwoFormToDeRham g o α)
      (harmonicTwoFormToDeRham g o α) < 0 := by
  have hs := congrArg (fun h : (metricHodgeLaplacianTwoForm g o).ker =>
    (h : DifferentialForm I M 2)) hstar
  rw [metricHodgeStarHarmonicTwoForm_coe] at hs
  rw [deRhamTwoFormPairing_harmonic, hs]
  change metricFormL2Inner g (α : DifferentialForm I M 2) (-(α : DifferentialForm I M 2)) < 0
  rw [← neg_one_smul ℝ (α : DifferentialForm I M 2)]
  rw [metricFormL2Inner_smul_right, neg_one_mul]
  exact neg_neg_of_pos (harmonic_norm_pos g o α hα)

end IndexTheory
