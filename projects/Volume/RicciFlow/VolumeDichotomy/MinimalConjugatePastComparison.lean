/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.MinimalConjugatePastExtension
import RicciFlow.VolumeDichotomy.ScalarDuhamel

/-! # Positive-source comparison depends only on strict-past rows -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- The terminal endpoint contributes no Lebesgue time mass, even when the
measure-valued row at zero is changed. -/
theorem ae_strict_past_on_closed_to_zero (s : ℝ) :
    ∀ᵐ t ∂(volume.restrict (Icc s 0)), t < 0 := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    ae_restrict_of_ae (Measure.ae_ne volume (0 : ℝ))] with t ht hne
  exact lt_of_le_of_ne ht.2 hne

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every spatial integral occurs at a strictly negative time, pointwise for
the initial row and almost everywhere for the source. -/
theorem PositiveSourceDuhamelComparisonStatement.congr_past
    {μ ν : M → ℝ → Measure M} (H : PositiveSourceDuhamelComparisonStatement hn μ)
    (heq : ∀ x t, t < 0 → μ x t = ν x t) :
    PositiveSourceDuhamelComparisonStatement hn ν := by
  intro x s hs U Q hU hQ hspace hU0 hQ0 hpde
  obtain ⟨hi,hqi,hti,hbound⟩ := H x s hs U Q hU hQ hspace hU0 hQ0 hpde
  have hQeq : (fun t => ∫ y, Q t y ∂μ x t) =ᵐ[volume.restrict (Icc s 0)]
      (fun t => ∫ y, Q t y ∂ν x t) := by
    filter_upwards [ae_strict_past_on_closed_to_zero s] with t ht
    rw [heq x t ht]
  refine ⟨?_,?_,hti.congr hQeq,?_⟩
  · rw [← heq x s hs]
    exact hi
  · filter_upwards [hqi,ae_strict_past_on_closed_to_zero s] with t hti ht
    rw [← heq x t ht]
    exact hti
  · rw [← heq x s hs,← integral_congr_ae hQeq]
    exact hbound

/-- The prescribed strict-past comparison transfers to the canonical Dirac
extension at nonnegative times. -/
theorem PositiveSourceDuhamelComparisonStatement.pastDirac
    (κ : M → ProbabilityTheory.Kernel ℝ M)
    (H : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t)) :
    PositiveSourceDuhamelComparisonStatement hn (fun x t => pastDiracKernel (κ x) x t) :=
  H.congr_past fun x _ ht => (pastDiracKernel_apply_of_neg (κ x) x ht).symm

end RicciFlow.VolumeDichotomy
