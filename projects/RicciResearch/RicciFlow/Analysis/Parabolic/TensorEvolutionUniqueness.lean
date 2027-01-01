/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Parabolic.QuasiLinear.TensorMaximalRegularity.Nonautonomous.Basic
import DifferentialGeometry.Analysis.Spectral.Intrinsic.CompactResolvent

/-!
# Uniqueness of the nonautonomous tensor evolution

Under the maximal-regularity contraction bound, two Duhamel solutions with
the same initial datum and the same differential equation have the same
forcing term, hence are the same solution. The fixed-point equation is
derived from the differential equation rather than assumed.
-/

noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.MaximalRegularity
open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Spectral
open scoped Manifold ContDiff NNReal

namespace RicciFlow.Analysis.Parabolic

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {r s : ℕ} {a T : ℝ}

private theorem nonautMap_fixed_of_equation
    (hT : 0 < T) (u0 : TensorHs g r s (a + 2))
    (A2 : ℝ → TensorHs g r s (a + 2) →L[ℝ] TensorHs g r s a)
    (hm2 : AEStronglyMeasurable A2 (timeMeasure T))
    (C2 : ℝ≥0) (hb2 : ∀ᵐ q ∂timeMeasure T, ‖A2 q‖ ≤ (C2 : ℝ))
    (A1 : ℝ → TensorHs g r s (a + 1) →L[ℝ] TensorHs g r s a)
    (hm1 : AEStronglyMeasurable A1 (timeMeasure T))
    (C1 : ℝ≥0) (hb1 : ∀ᵐ q ∂timeMeasure T, ‖A1 q‖ ≤ (C1 : ℝ))
    (force : timeL2 (TensorHs g r s a) T)
    (heq : (timeH1.timeDeriv _ T (maximalRegularityDuhamelMap a hT u0 force) :
        ℝ → TensorHs g r s a) =ᵐ[timeMeasure T]
      fun q =>
        timeScaleLaplacian a (maximalRegularityDuhamelSolutionField a hT u0 force) q +
        A2 q (maximalRegularityDuhamelSolutionField a hT u0 force q) +
        A1 q (maximalRegularityDuhamelSolutionFieldHa1 a hT u0 force q)) :
    Function.IsFixedPt (nonautMap a hT u0 A2 hm2 C2 hb2 A1 hm1 C1 hb1) force := by
  rw [maximalRegularityDuhamelMap_timeDeriv_eq
    (h_compact := tensorResolventL2_isCompactOperator g r s)] at heq
  change nonautMap a hT u0 A2 hm2 C2 hb2 A1 hm1 C1 hb1 force = force
  apply Lp.ext
  unfold nonautMap
  filter_upwards [heq,
    Lp.coeFn_add
      (timeScaleLaplacian a (maximalRegularityDuhamelSolutionField a hT u0 force)) force,
    Lp.coeFn_add
      (timeOp A2 hm2 C2 hb2 (maximalRegularityDuhamelSolutionField a hT u0 force))
      (timeOp A1 hm1 C1 hb1 (maximalRegularityDuhamelSolutionFieldHa1 a hT u0 force)),
    timeOp_apply_ae A2 hm2 C2 hb2 (maximalRegularityDuhamelSolutionField a hT u0 force),
    timeOp_apply_ae A1 hm1 C1 hb1 (maximalRegularityDuhamelSolutionFieldHa1 a hT u0 force)]
    with q hq hsum hpair htwo hone
  simp only [Pi.add_apply] at hsum hpair
  rw [hsum, add_assoc] at hq
  rw [hpair, htwo, hone]
  exact (add_left_cancel hq).symm

/-- The actual nonautonomous differential equation determines a unique
Duhamel forcing term under the contraction bound. Consequently the associated
strong solution and both of its spatial Sobolev representatives are unique. -/
theorem nonautonomous_duhamel_forcing_unique
    (hT : 0 < T) (hT1 : T ≤ 1) (u0 : TensorHs g r s (a + 2))
    (A2 : ℝ → TensorHs g r s (a + 2) →L[ℝ] TensorHs g r s a)
    (hm2 : AEStronglyMeasurable A2 (timeMeasure T))
    (C2 : ℝ≥0) (hb2 : ∀ᵐ q ∂timeMeasure T, ‖A2 q‖ ≤ (C2 : ℝ))
    (A1 : ℝ → TensorHs g r s (a + 1) →L[ℝ] TensorHs g r s a)
    (hm1 : AEStronglyMeasurable A1 (timeMeasure T))
    (C1 : ℝ≥0) (hb1 : ∀ᵐ q ∂timeMeasure T, ‖A1 q‖ ≤ (C1 : ℝ))
    (hsmall : (C2 : ℝ) * (1 + T) + (C1 : ℝ) * (2 * Real.sqrt T) < 1)
    (force₁ force₂ : timeL2 (TensorHs g r s a) T)
    (heq₁ : (timeH1.timeDeriv _ T (maximalRegularityDuhamelMap a hT u0 force₁) :
        ℝ → TensorHs g r s a) =ᵐ[timeMeasure T]
      fun q =>
        timeScaleLaplacian a (maximalRegularityDuhamelSolutionField a hT u0 force₁) q +
        A2 q (maximalRegularityDuhamelSolutionField a hT u0 force₁ q) +
        A1 q (maximalRegularityDuhamelSolutionFieldHa1 a hT u0 force₁ q))
    (heq₂ : (timeH1.timeDeriv _ T (maximalRegularityDuhamelMap a hT u0 force₂) :
        ℝ → TensorHs g r s a) =ᵐ[timeMeasure T]
      fun q =>
        timeScaleLaplacian a (maximalRegularityDuhamelSolutionField a hT u0 force₂) q +
        A2 q (maximalRegularityDuhamelSolutionField a hT u0 force₂ q) +
        A1 q (maximalRegularityDuhamelSolutionFieldHa1 a hT u0 force₂ q)) :
    force₁ = force₂ := by
  have hc := nonautMap_contract (tensorResolventL2_isCompactOperator g r s)
    hT hT1 u0 A2 hm2 C2 hb2 A1 hm1 C1 hb1 hsmall
  exact hc.fixedPoint_unique'
    (nonautMap_fixed_of_equation hT u0 A2 hm2 C2 hb2 A1 hm1 C1 hb1 force₁ heq₁)
    (nonautMap_fixed_of_equation hT u0 A2 hm2 C2 hb2 A1 hm1 C1 hb1 force₂ heq₂)

end RicciFlow.Analysis.Parabolic
