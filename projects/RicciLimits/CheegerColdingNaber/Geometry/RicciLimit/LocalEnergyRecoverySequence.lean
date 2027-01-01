/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.LocalEnergyRecovery
import CheegerColdingNaber.Topology.SlowDiagonal
import CheegerColdingNaber.Geometry.RicciLimit.IntrinsicAdaptivePatchEnergySequence
import CheegerColdingNaber.MeasureTheory.InteriorMassExhaustion
import CheegerColdingNaber.Geometry.RicciLimit.GeometricPointwiseEnergy
import CheegerColdingNaber.Geometry.RicciLimit.GeometricSampledEnergy
import CheegerColdingNaber.MeasureTheory.PointwiseLipschitzEnergy
import CheegerColdingNaber.Geometry.RicciLimit.LocalMeasuredGeometry
import CheegerColdingNaber.MeasureTheory.AmbientSampledEnergyCover
import CheegerColdingNaber.Geometry.Comparison.RicciMeasuredSupport
import CheegerColdingNaber.Geometry.Comparison.RicciBallInterior
import CheegerColdingNaber.Geometry.Comparison.RicciBallLimitDoubling
import CheegerColdingNaber.MeasureTheory.CompactMeasureTransport

/-! All-index upper-energy recovery on the original varying manifolds.
A slow tolerance diagonal retains every source index and the same limit measure. -/

universe v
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

theorem exists_local_ricci_pointwise_energy_recovery_sequence
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {R : ℝ} (hR : 0 < R)
    (hRic : ∀ q : ℝ, 0 < q → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (3 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {Z : Type v} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i x y, edist (e i x) (e i y) =
      riemannianEDistOf (g i) (x : M i) (y : M i))
    (L : TopologicalSpace.NonemptyCompacts Z)
    (hL : Tendsto (fun i => hausdorffDist (range (e i)) (L : Set Z)) atTop (𝓝 0))
    (ν : ProbabilityMeasure Z) (hνL : (ν : Measure Z) (L : Set Z) = 1) (p : Z)
    (F : Z → ℝ) {A : ℝ≥0} (hF : LipschitzWith A F) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) R hR).map (e i))
      atTop (𝓝 ν) →
    Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩) atTop (𝓝 p) →
    ∃ (u : ∀ i, M i → ℝ) (C : ℕ → ℝ≥0),
      Tendsto (fun i => (C i : ℝ)) atTop (𝓝 (A : ℝ)) ∧
      (∀ i x y, edist (u i x) (u i y) ≤ (C i : ℝ≥0∞) * riemannianEDistOf (g i) x y) ∧
      (∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
        ∀ x : riemannianClosedBallOf (g i) (o i) R, |u i x - F (e i x)| < η) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop,
        (∫ x in riemannianBallOf (g i) (o i) R, Geometry.Operator.normGradSqFun (g i) (u i) x
          ∂riemannianVolumeMeasure I (M i) (g i)) /
          (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) R) ≤
        (∫ x : L, (pointwiseLipschitz (F ∘ (Subtype.val : L → Z)) x).toReal ^ 2
          ∂((ν : Measure Z).comap Subtype.val)) + η := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hν hp
  let E₀ := ∫ x : L, (pointwiseLipschitz (F ∘ (Subtype.val : L → Z)) x).toReal ^ 2
    ∂((ν : Measure Z).comap Subtype.val)
  let energy (i : ℕ) (u : M i → ℝ) :=
    (∫ x in riemannianBallOf (g i) (o i) R, Geometry.Operator.normGradSqFun (g i) u x
      ∂riemannianVolumeMeasure I (M i) (g i)) /
      (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) R)
  let r : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp only [r]; positivity
  have hrzero : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 0) := by
    simpa only [r, NNReal.coe_div, NNReal.coe_one, NNReal.coe_add, NNReal.coe_natCast] using
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let P (n i : ℕ) : Prop := ∃ u : M i → ℝ,
    (∀ x y, edist (u x) (u y) ≤ ENNReal.ofReal ((A : ℝ) + r n) *
      riemannianEDistOf (g i) x y) ∧
    (∀ x : riemannianClosedBallOf (g i) (o i) R, |u x - F (e i x)| < r n) ∧
    energy i u ≤ E₀ + r n
  have hP (n : ℕ) : ∀ᶠ i in atTop, P n i :=
    eventually_exists_local_ricci_pointwise_energy_recovery
      M g hg o hR hRic e he L hL ν hνL p F hF hν hp (r n) (hr n)
  obtain ⟨k, hk, hgood⟩ := Filter.exists_slow_diagonal P hP
  let C (i : ℕ) : ℝ≥0 := A + r (k i)
  have hClim : Tendsto (fun i => (C i : ℝ)) atTop (𝓝 (A : ℝ)) := by
    simpa only [C, NNReal.coe_add, add_zero, Function.comp_apply] using
      (hrzero.comp hk).const_add (A : ℝ)
  have hCenn (i : ℕ) : (C i : ℝ≥0∞) = ENNReal.ofReal ((A : ℝ) + r (k i)) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    rfl
  have hex (i : ℕ) : ∃ u : M i → ℝ,
      (∀ x y, edist (u x) (u y) ≤ (C i : ℝ≥0∞) * riemannianEDistOf (g i) x y) ∧
      (P (k i) i → (∀ x : riemannianClosedBallOf (g i) (o i) R,
        |u x - F (e i x)| < r (k i)) ∧ energy i u ≤ E₀ + r (k i)) := by
    by_cases hi : P (k i) i
    · obtain ⟨u, hu, happ, henergy⟩ := hi
      exact ⟨u, fun x y => by rw [hCenn]; exact hu x y, fun _ => ⟨happ, henergy⟩⟩
    · obtain ⟨u, hu, _⟩ := exists_intrinsic_lipschitz_extension_of_realization
        (g i) (e i) (he i) hF
      refine ⟨u, fun x y => (hu x y).trans ?_, fun h => (hi h).elim⟩
      apply mul_le_mul ?_ le_rfl (by positivity) (by positivity)
      exact ENNReal.coe_le_coe.mpr (le_add_of_nonneg_right (r (k i)).coe_nonneg)
  choose u hu hclaims using hex
  refine ⟨u, C, hClim, hu, ?_, ?_⟩
  · intro η hη
    filter_upwards [hgood, (hrzero.comp hk).eventually (gt_mem_nhds hη)] with i hi hj
    exact fun x => ((hclaims i hi).1 x).trans hj
  · intro η hη
    filter_upwards [hgood, (hrzero.comp hk).eventually (gt_mem_nhds hη)] with i hi hj
    change (r (k i) : ℝ) < η at hj
    change energy i (u i) ≤ E₀ + η
    exact (hclaims i hi).2.trans (by linarith)
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
