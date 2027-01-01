/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedKernelSupersolutionMonotonicity
import RicciFlow.VolumeDichotomy.MinimalConjugatePastProposition22
import RicciFlow.VolumeDichotomy.ConjugateMinimalMetricUnit

/-! # Direct homogeneous heat comparison for the chosen classical kernel -/
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Analysis.Parabolic
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [SigmaCompactSpace M] [ConnectedSpace M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
  [T2Space (TangentBundle 𝓘(ℝ, E) N)] [SigmaCompactSpace N] [ConnectedSpace N]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original homogeneous supersolution contract needs no viscosity or
parabolic Weyl input. The bounded forward solutions come from the actual
closed witness, and the chosen minimal family's strict past has mass one. -/
theorem CandidateCanonicalLimitWitness.nonnegativeHeatComparison_of_minimal
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o) (κ : M → Kernel ℝ M)
    (hmin : HasMinimalRescaledPoleKernels hn (fun p t => κ p t)) :
    NonnegativeHeatSupersolutionComparisonStatement hn (fun p t => κ p t) := by
  intro p a ha v hv hs hP hpos
  let l := a - 1
  have hla : l < a := by dsimp [l]; linarith
  obtain ⟨k,H⟩ := hmin 1 l 0 zero_lt_one (hla.trans ha) zero_lt_one p
  have hrow : transportedPoleMeasure hn (fun p t => κ p t) 1 0 p = fun t => κ p t := by
    funext t
    rw [transportedPoleMeasure_zero,div_one]
  rw [hrow] at H
  have hm (t : ℝ) (ht : t ∈ Ioo l 0) : κ p t univ ≤ 1 := by
    have hmark := W.minimal_pastDiracKernel_isMarkov κ hmin p
    have hprob : IsProbabilityMeasure (pastDiracKernel (κ p) p t) := hmark.isProbabilityMeasure t
    rw [pastDiracKernel_apply_of_neg (κ p) p ht.2] at hprob
    exact (measure_univ (μ := κ p t)).le
  have hder (t : ℝ) (ht : t ∈ Ioo a 0) (x : M) :
      DifferentiableAt ℝ (fun s => v s x) t ∧
        0 ≤ heatOperator (localSignScaledMetric hn 1 zero_lt_one) v t x := by
    obtain ⟨d,hd,hineq⟩ := hP t (Ioo_subset_Icc_self ht) x
    have h := hd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    refine ⟨h.differentiableAt, ?_⟩
    rw [heatOperator,h.deriv, localSignScaledMetric_unit_eq]
    exact sub_nonneg.mpr hineq
  have hz := W.closedKernel_supersolution_lintegral_le zero_lt_one zero_lt_one hla ha le_rfl
    H.fundamental H.represents hm v hv hpos (hs a ⟨le_rfl,ha.le⟩)
    (fun t ht => (hs t (Ioo_subset_Icc_self ht)).of_le (by simp))
    (fun t ht x => (hder t ht x).1) (fun t ht x => (hder t ht x).2)
  simp only [ite_true] at hz
  have hn0 := hpos a ⟨le_rfl,ha.le⟩
  have hi := (lintegral_ofReal_ne_top_iff_integrable
    (hs a ⟨le_rfl,ha.le⟩).continuous.aestronglyMeasurable (ae_of_all _ hn0)).mp
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hz)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn0)] at hz
  exact ⟨hi,(ENNReal.ofReal_le_ofReal_iff (hpos 0 ⟨ha.le,le_rfl⟩ p)).mp hz⟩

end RicciFlow.VolumeDichotomy
