/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.InteriorPoincare
import CheegerColdingNaber.MeasureTheory.CompactMeasureTransport
import CheegerColdingNaber.Analysis.Sobolev.RelaxedPoincare
import CheegerColdingNaber.Geometry.Comparison.RicciInteriorBallLimit
import CheegerColdingNaber.Geometry.RicciLimit.InteriorBallHausdorff
import CheegerColdingNaber.Topology.MetricSpace.HausdorffSelection
import CheegerColdingNaber.MeasureTheory.PointwiseEnergyRestriction

/-! Local Poincare at every interior center in the original measured realization. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory NNReal BoundedContinuousFunction
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry Geometry.Operator Integral.Measure BonnetMyers _root_.Metric
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Local Poincare for every relaxed slope in the original limit L2 space. -/
theorem integral_cond_variance_le_relaxed_slope_energy_of_local_ricci_limit
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (hn : 2 ≤ Module.finrank ℝ E) {R : ℝ} (hR : 0 < R)
    (hRic : ∀ a : ℝ, 0 < a → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (3 * R))
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(a ^ 2))))
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i x y, edist (e i x) (e i y) =
      riemannianEDistOf (g i) (x : M i) (y : M i))
    (L : TopologicalSpace.NonemptyCompacts Z)
    (hL : Tendsto (fun i => hausdorffDist (range (e i)) (L : Set Z)) atTop (𝓝 0))
    (ν : ProbabilityMeasure Z) (p : Z) (z : L) {r : ℝ} (hr : 0 < r)
    (hmargin : dist (z : Z) p + 3 * r < R)
    (u v : Lp ℝ 2 ((ν : Measure Z).comap (Subtype.val : L → Z)))
    (huv : IsRelaxedSlope ((ν : Measure Z).comap (Subtype.val : L → Z)) u v) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) R hR).map (e i))
      atTop (𝓝 ν) →
    Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩) atTop (𝓝 p) →
    (∫ x : L, (u x - ∫ y : L, u y
      ∂((ν : Measure Z).comap Subtype.val)[|ball z r]) ^ 2
      ∂((ν : Measure Z).comap Subtype.val)[|ball z r]) ≤
      (8 * r ^ 2 * (2 : ℝ) ^ (Module.finrank ℝ E - 1) *
        (3 : ℝ) ^ Module.finrank ℝ E) *
      (∫ x : L, v x ^ 2
        ∂((ν : Measure Z).comap Subtype.val)[|ball z (3 * r)]) := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hν hp
  let μ := (ν : Measure Z).comap (Subtype.val : L → Z)
  have hsupp := support_eq_of_riemannianBall_realization_of_eventually_local_ricci
    M g hg o (by norm_num : 0 ≤ (1 : ℝ)) hR (hRic 1 zero_lt_one) e he L ν hL hν
  have haeL : ∀ᵐ w ∂(ν : Measure Z), w ∈ (L : Set Z) := by
    rw [ae_iff, ← hsupp]
    exact (ν : Measure Z).measure_compl_support
  have hemb : MeasurableEmbedding (Subtype.val : L → Z) :=
    MeasurableEmbedding.subtype_coe L.isCompact.measurableSet
  let : IsProbabilityMeasure μ := hemb.isProbabilityMeasure_comap (by
    rw [show range (Subtype.val : L → Z) = (L : Set Z) from Subtype.range_coe]
    exact haeL)
  have hsuppμ : μ.support = univ :=
    Measure.support_comap_subtype_eq_univ (ν : Measure Z) L.isCompact.isClosed hsupp
  have hpos {s : ℝ} (hs : 0 < s) : μ (ball z s) ≠ 0 := by
    exact ne_of_gt ((Measure.mem_support_iff_forall z).mp
      (hsuppμ.symm ▸ mem_univ z) _ (ball_mem_nhds z hs))
  let νr := μ[|ball z r]
  let ρ := μ[|ball z (3 * r)]
  let : IsProbabilityMeasure νr := ProbabilityTheory.cond_isProbabilityMeasure (hpos hr)
  have hρpos := hpos (by positivity : 0 < 3 * r)
  let c := (μ (ball z r))⁻¹
  let d := (μ (ball z (3 * r)))⁻¹
  have hc : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (hpos hr)
  have hd : d ≠ ⊤ := ENNReal.inv_ne_top.mpr hρpos
  have hνle : νr ≤ c • μ := by
    dsimp only [νr, ProbabilityTheory.cond, c]
    gcongr
    exact μ.restrict_le_self
  have hρle : ρ ≤ d • μ := by
    dsimp only [ρ, ProbabilityTheory.cond, d]
    gcongr
    exact μ.restrict_le_self
  apply variance_le_energy_of_relaxedSlope μ νr ρ hc hd hνle hρle (by positivity) _ huv
  intro F A hF
  exact integral_cond_variance_le_intrinsic_pointwise_energy_of_local_ricci_limit
    M g hg o hn hR hRic e he L hL ν p z hr hmargin F hF hν hp
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
