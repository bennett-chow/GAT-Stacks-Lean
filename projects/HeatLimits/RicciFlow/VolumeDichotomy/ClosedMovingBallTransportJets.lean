/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingBallChartDomains
import RicciFlow.VolumeDichotomy.UniformMetricReference

/-! # Relative metric jets on one original closed-source tail -/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy.CandidateCanonicalLimitWitness

variable {E M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
  (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Original fixed-reference convergence gives actual moving-model relative
jets on every retained compact slab, with its one original witness tail. -/
theorem eventually_closed_relative_metric_jets
    (n : ℕ) {a b : ℝ} (hab : a ≤ b)
    (hwin : Icc a b ⊆ (classicalSlab n).carrier)
    {K : Set M} (hK : IsCompact K) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ s ∈ Icc a b, ∀ x ∈ K, ∀ k ≤ m,
      metricDerivNorm k (W.metricExtension n j s)
        (canonicalMetricFamily g f 1 hn.1 hn.2.1 s)
        (canonicalMetricFamily g f 1 hn.1 hn.2.1 s) x < ε := by
  have hg : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,
        (canonicalMetricFamily g f 1 hn.1 hn.2.1 z.1).inner z.2⟩ : Bundle.TotalSpace
          (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)))
      (Icc a b ×ˢ univ) := by
    let D := RealTimeInterval.ancient 1
    have hD : D.carrier ⊆ canonicalTimeDomain 1 := by
      intro t ht
      have ht' : t < 1 := by
        simpa only [D, RealTimeInterval.ancient_carrier, mem_Iio] using ht
      change 0 < 1 - 1 * t
      linarith
    have hS := canonicalSolutionOn_isSolutionOn g f 1 hn.1 hn.2.1 D hD
    apply hS.smoothMetric.metricCLMSection_contMDiffOn
    intro t ht
    simp only [D, RealTimeInterval.ancient_regular, mem_Iio]
    have ht0 : t ≤ 0 := (hwin ht).2
    linarith
  have hconv : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, ∀ s ∈ Icc a b,
      metricDerivNormSupOn K m (W.metricExtension n j s)
        (canonicalMetricFamily g f 1 hn.1 hn.2.1 s) g < η := by
    intro η hη
    obtain ⟨j₀, hj⟩ := W.metricExtension_converges n hK m hwin hη
    filter_upwards [eventually_ge_atTop j₀] with j hj'
    intro s hs
    have h := (hj j hj').2 s hs
    change metricDerivNormSupOn K m (W.metricExtension n j s)
      (canonicalMetricFamily g f 1 hn.1 hn.2.1 s)
      (canonicalMetricFamily g f 1 hn.1 hn.2.1 0) < η at h
    simpa only [canonicalMetricFamily_zero] using h
  exact eventually_relative_metric_jets_lt g
    (canonicalMetricFamily g f 1 hn.1 hn.2.1) (W.metricExtension n)
    hab hg hK m hconv hε

end RicciFlow.VolumeDichotomy.CandidateCanonicalLimitWitness
