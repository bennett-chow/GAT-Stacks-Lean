/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingBallChartDomains
import RicciFlow.VolumeDichotomy.UniformMetricReference
import DifferentialGeometry.Geometry.Metric.Comparison.IntrinsicBallImage
import DifferentialGeometry.Topology.Manifold.LocalCompactness

/-! # Whole source balls captured by the same late comparison column -/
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

/-- Fixed compact buffers suffice to capture every point of each actual source
ball. One column works simultaneously for the whole time slab; no source-ball
inclusion or inverse convergence is assumed. -/
theorem eventually_closed_source_ball_subset_image
    (n : ℕ) {a b : ℝ} (hab : a ≤ b)
    (hwin : Icc a b ⊆ (classicalSlab n).carrier)
    {K : Set M} (hK : IsCompact K) (p : M) (A R : ℝ → ℝ)
    (hcompact : ∀ s ∈ Icc a b, IsCompact
      (riemannianClosedBallOf (canonicalMetricFamily g f 1 hn.1 hn.2.1 s) p (R s)))
    (hbuffer : ∀ s ∈ Icc a b,
      riemannianClosedBallOf (canonicalMetricFamily g f 1 hn.1 hn.2.1 s) p (R s) ⊆ K)
    (hmargin : ∀ s ∈ Icc a b, 2 * A s < R s) :
    ∀ᶠ j in atTop, ∀ s ∈ Icc a b,
      riemannianBallOf (W.closedComparisonMetric n j s)
        (W.commonMaps ((W.tail n).offset + j) p) (A s) ⊆
      (W.commonMaps ((W.tail n).offset + j) : M → N) ''
        riemannianClosedBallOf (canonicalMetricFamily g f 1 hn.1 hn.2.1 s) p (R s) := by
  let : RegularSpace M :=
    DifferentialGeometry.Topology.Manifold.regularSpace_of_chartedSpace 𝓘(ℝ, E)
  let : RegularSpace N :=
    DifferentialGeometry.Topology.Manifold.regularSpace_of_chartedSpace 𝓘(ℝ, E)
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
      metricDerivNormSupOn K 0 (W.metricExtension n j s)
        (canonicalMetricFamily g f 1 hn.1 hn.2.1 s) g < η := by
    intro η hη
    obtain ⟨j₀, hj⟩ := W.metricExtension_converges n hK 0 hwin hη
    filter_upwards [eventually_ge_atTop j₀] with j hj'
    intro s hs
    have h := (hj j hj').2 s hs
    change metricDerivNormSupOn K 0 (W.metricExtension n j s)
      (canonicalMetricFamily g f 1 hn.1 hn.2.1 s)
      (canonicalMetricFamily g f 1 hn.1 hn.2.1 0) < η at h
    simpa only [canonicalMetricFamily_zero] using h
  have hrel := eventually_relative_metric_jets_lt g
    (canonicalMetricFamily g f 1 hn.1 hn.2.1) (W.metricExtension n)
    hab hg hK 0 hconv (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hrel, W.eventually_subset_closedChartAgreement n hK] with j hj hU
  intro s hs
  let G := canonicalMetricFamily g f 1 hn.1 hn.2.1 s
  let Φ := W.commonMaps ((W.tail n).offset + j)
  apply PartialDiffeomorph.riemannianBallOf_subset_image_of_metric_lower G
    (W.closedComparisonMetric n j s) Φ (by norm_num : (0 : ℝ) ≤ 2)
    (hcompact s hs) ((hbuffer s hs).trans (hU.trans (W.closedChartAgreement_subset n j)))
    (r := (R s - 2 * A s) / 2)
  · intro x hx v
    have hxK := hbuffer s hs hx
    have heq := W.closedChartAgreement_metric n j (hU hxK) s v v
    have hd := metricDifference_abs_le (W.metricExtension n j s) G G x v v
    have hv := metric_inner_self_nonneg G x v
    rw [mul_assoc, Real.mul_self_sqrt hv] at hd
    have hh := (hj s hs x hxK 0 le_rfl).le
    have ha := abs_le.mp (hd.trans (mul_le_mul_of_nonneg_right hh hv))
    change G.inner x v v ≤ 2 ^ 2 * _
    rw [← heq]
    nlinarith [metric_inner_self_nonneg (W.metricExtension n j s) x v]
  · change riemannianEDistOf G p p < ENNReal.ofReal _
    rw [riemannianEDistOf_self]
    exact ENNReal.ofReal_pos.mpr (by linarith [hmargin s hs])
  · linarith [hmargin s hs]

end RicciFlow.VolumeDichotomy.CandidateCanonicalLimitWitness
