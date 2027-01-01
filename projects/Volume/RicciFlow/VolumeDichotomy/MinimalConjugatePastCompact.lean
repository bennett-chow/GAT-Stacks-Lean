/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.MinimalConjugatePastExtensionRegularity
import RicciFlow.VolumeDichotomy.ClosedRegularityReduction

/-! # The compact coordinate approximation contract is invariant in the strict past -/
noncomputable section
open Set Filter Function MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Both the original coordinate test and every measure in the compact error
budget occur strictly before zero. The approximation field is unchanged. -/
theorem HasCompactHeatCoordinateApproximation.congr_past
    {μ ν : M → ℝ → Measure M} (H : HasCompactHeatCoordinateApproximation hn μ)
    (heq : ∀ x t, t < 0 → μ x t = ν x t) : HasCompactHeatCoordinateApproximation hn ν := by
  intro p ε r Y hY a b hab hband
  have hYold : SingleHeatCoordinateTest hn (μ p) ε r Y :=
    hY.congr_past fun t ht => (heq p t ht).symm
  obtain ⟨w,U,C,hU,hJU,hC,hw,hzero,hcost⟩ := H p ε r Y hYold a b hab hband
  let q := (r ^ 2)⁻¹
  let G := localSignScaledMetric hn q (inv_pos.mpr (sq_pos_of_pos hY.radius_pos))
  have hq : 0 < q := inv_pos.mpr (sq_pos_of_pos hY.radius_pos)
  have htneg (t : ℝ) (ht : t ∈ Icc a b) : t/q < 0 := by
    apply div_neg_of_neg_of_pos _ hq
    have hh := (hband ht).2
    linarith [hY.epsilon_pos]
  have he : (fun t => ENNReal.ofReal
      (∫ x, unitCoordinateError G (Icc a b) w t x ∂μ p (t/q)))
      =ᵐ[volume.restrict (Icc a b)]
      (fun t => ENNReal.ofReal
        (∫ x, unitCoordinateError G (Icc a b) w t x ∂ν p (t/q))) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [heq p (t/q) (htneg t ht)]
  refine ⟨w,U,C,hU,hJU,hC,hw,hzero,?_⟩
  rw [← lintegral_congr_ae he]
  exact hcost

end RicciFlow.VolumeDichotomy
