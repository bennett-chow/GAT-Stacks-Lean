/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Comparison.InteriorBallComparison
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.MeasureTheory.ProbabilityWeightLimit

/-! Sharp Bishop--Gromov comparison for positively weighted actual measured Ricci-ball limits.
Source: CC I(1.5)--(1.12); Chow GSM245/tex/chow-lecture11.tex,
Bishop-Gromov relative volume comparison theo. Absolute normalization cancels. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory NNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry BonnetMyers _root_.Metric Filter _root_.Topology Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem weighted_measured_riemannian_limit_closedBall_ratio_of_eventually_ricci
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q R : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (hRic : ∀ᶠ i in atTop, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i x y, edist (e i x) (e i y) =
      riemannianEDistOf (g i) (x : M i) (y : M i))
    (L : TopologicalSpace.NonemptyCompacts Z)
    (hL : Tendsto (fun i => hausdorffDist (range (e i)) (L : Set Z)) atTop (𝓝 0))
    (μ : FiniteMeasure Z) (w : ℕ → ℝ≥0) (hμ : μ ≠ 0) (p z : Z) (hz : z ∈ L)
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hmargin : dist z p + s < R) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => w i •
      ((riemannianBallProbability (g i) (hg i) (o i) R hR).map (e i)).toFiniteMeasure)
      atTop (𝓝 μ) →
    Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩) atTop (𝓝 p) →
    (μ : Measure Z) (closedBall z s) ≤
      ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) s /
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r) *
        (μ : Measure Z) (closedBall z r) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  let : Nonempty Z := ⟨p⟩
  dsimp only
  intro hconv hp
  have hprob := (ProbabilityMeasure.tendsto_of_smul_toFiniteMeasure_tendsto _ w hconv hμ).2
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
  let : ∀ i, T3Space (M i) := fun _ => inferInstance
  let : ∀ i, RiemannianBundle (fun x : M i => TangentSpace I x) :=
    fun i => ⟨(g i).toRiemannianMetric⟩
  let : ∀ i, IsContinuousRiemannianBundle E (fun x : M i => TangentSpace I x) :=
    fun i => ⟨⟨(g i).inner, (g i).contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : ∀ i, MetricSpace (M i) := fun i => HopfRinow.riemMetricSpace (I := I) (M := M i)
  let X (i : ℕ) : Type _ := riemannianClosedBallOf (g i) (o i) R
  let : ∀ i, CompactSpace (X i) :=
    fun i => isCompact_iff_compactSpace.mp ((hg i).closedEBall_isCompact (o i) R)
  let : ∀ i, Nonempty (X i) := fun i => ⟨⟨o i, by
    change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
    rw [riemannianEDistOf_self]; exact bot_le⟩⟩
  have heiso (i : ℕ) : Isometry (e i) := fun x y =>
    (he i x y).trans (IsRiemannianManifold.out (I := I) (x : M i) (y : M i)).symm
  obtain ⟨x, hx⟩ := ContinuousMap.exists_source_tendsto_of_hausdorffDist X
    (fun i => ⟨e i, (heiso i).continuous⟩) hL hz
  have hh := measured_riemannian_limit_closedBall_ratio_of_eventually_ricci M g hg o hq hR hRic
    e he x μ.normalize p z hr hrs hmargin hprob hp hx
  have hmeq : (μ : Measure Z) = μ.mass • (μ.normalize : Measure Z) := by
    have ht := congrArg (fun τ : FiniteMeasure Z => (τ : Measure Z))
      μ.self_eq_mass_smul_normalize
    simpa only [FiniteMeasure.toMeasure_smul,
      ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure] using ht
  rw [hmeq]
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  exact (mul_le_mul_right hh (μ.mass : ℝ≥0∞)).trans_eq (by ac_rfl)
/-- The all-index weighted Ricci API, retained as a projection. -/
theorem weighted_measured_riemannian_limit_closedBall_ratio
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {q R : ℝ} (hq : 0 ≤ q) (hR : 0 < R)
    (hRic : ∀ i, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i x y, edist (e i x) (e i y) =
      riemannianEDistOf (g i) (x : M i) (y : M i))
    (L : TopologicalSpace.NonemptyCompacts Z)
    (hL : Tendsto (fun i => hausdorffDist (range (e i)) (L : Set Z)) atTop (𝓝 0))
    (μ : FiniteMeasure Z) (w : ℕ → ℝ≥0) (hμ : μ ≠ 0) (p z : Z) (hz : z ∈ L)
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hmargin : dist z p + s < R) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => w i •
      ((riemannianBallProbability (g i) (hg i) (o i) R hR).map (e i)).toFiniteMeasure)
      atTop (𝓝 μ) →
    Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩) atTop (𝓝 p) →
    (μ : Measure Z) (closedBall z s) ≤
      ENNReal.ofReal (hyperbolicRadialVolume q (Module.finrank ℝ E - 1) s /
        hyperbolicRadialVolume q (Module.finrank ℝ E - 1) r) *
        (μ : Measure Z) (closedBall z r) := by
  exact weighted_measured_riemannian_limit_closedBall_ratio_of_eventually_ricci
    M g hg o hq hR (Eventually.of_forall hRic) e he L hL μ w hμ p z hz hr hrs hmargin

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
