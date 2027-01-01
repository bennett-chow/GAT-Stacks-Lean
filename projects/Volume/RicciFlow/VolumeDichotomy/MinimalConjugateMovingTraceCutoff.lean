/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.MinimalConjugateMovingTraceClosedBand
import RicciFlow.VolumeDichotomy.RegularitySpatialCutoffGerm

/-! # Terminal trace of the actual shrinker spatial cutoff -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The genuine moving potential cutoff has its expected terminal value
against every represented subprobability fundamental density. -/
theorem IsMinimalConjugateDensity.regularitySpatialCutoff_trace
    {hn : normalizedGradientRicciSoliton g f} {Q : ℝ} (hQ : 0 < Q)
    {l h : ℝ} {p : M} {ν : ℝ → Measure M} {k : ℝ → M → ℝ}
    (H : IsMinimalConjugateDensity (localSignScaledMetric hn Q hQ) l h p ν k)
    (hm : ∀ t ∈ Ioo l h, ν t univ ≤ 1) (hlh : l < h) (hh : h < Q)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hzero : ∀ z ≥ (2 : ℝ), χ z = 0)
    {R : ℝ} (hR : 0 < R) :
    Tendsto (fun t => ∫ x, regularitySpatialCutoff hn Q χ R t x ∂ν t)
      (𝓝[<] h) (𝓝 (regularitySpatialCutoff hn Q χ R h p)) := by
  obtain ⟨K,hK,hsupport⟩ := regularitySpatialCutoff_uniform_support hn hQ hh hR hzero
  have hc : ContinuousOn (Function.uncurry (regularitySpatialCutoff hn Q χ R))
      (Icc l h ×ˢ (univ : Set M)) :=
    (regularitySpatialCutoff_joint_smooth hn hQ hχ R).continuousOn.mono
      (fun z hz => ⟨hz.1.2.trans_lt hh,hz.2⟩)
  exact H.fundamental.moving_trace H.represents hm le_rfl hlh
    (regularitySpatialCutoff hn Q χ R) hc hK (fun t ht => hsupport t ht.2)

end RicciFlow.VolumeDichotomy
