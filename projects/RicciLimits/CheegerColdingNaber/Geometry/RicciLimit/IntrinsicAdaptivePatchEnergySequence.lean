/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciLimit.IntrinsicAdaptivePatchEnergy
import CheegerColdingNaber.MeasureTheory.FinitePatchCostLimit

/-! Actual coarse-patch competitors along the original measured realization. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory Function Metric
open scoped Manifold ContDiff Topology NNReal ENNReal ProbabilityTheory
namespace DifferentialGeometry
open Geometry.Operator Integral.Measure Geometry.Riemannian
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- A fixed coarse cover produces actual source competitors with energy bounded
by its cost in the limiting measure. Only the measured realization converges;
the source functions and their gradient-energy estimates are constructed. -/
theorem eventually_exists_intrinsic_adaptive_patch_energy
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {ρ : ℝ} (hρ : 0 < ρ)
    {Z ι : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [Fintype ι]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) ρ → Z)
    (he : ∀ i x y, edist (e i x) (e i y) = riemannianEDistOf (g i) (x : M i) (y : M i))
    (S : TopologicalSpace.NonemptyCompacts Z)
    (hHaus : Tendsto (fun i => hausdorffDist (range (e i)) (S : Set Z)) atTop (𝓝 0))
    {F : Z → ℝ} {A c ξ Rmax : ℝ≥0} (hF : LipschitzWith A F) (hc : 0 < c) (hξ : 0 < ξ)
    (z : ι → Z) (r R : ι → ℝ) (a K : ι → ℝ≥0)
    (ha : ∀ j, 0 < a j) (hamax : ∀ j, a j ≤ Rmax) (hKA : ∀ j, K j ≤ A)
    (hrR : ∀ j, r j < R j)
    (hcoarse : ∀ j, ∀ x ∈ (S : Set Z) ∩ closedBall (z j) (R j),
      ∀ y ∈ (S : Set Z) ∩ closedBall (z j) (R j), (ξ : ℝ) * a j < dist x y →
        |F x - F y| ≤ (K j : ℝ) * dist x y)
    (hsep : ∀ j k, j ≠ k → ∀ x ∈ closedBall (z j) (r j),
      ∀ y ∈ closedBall (z k) (r k), (c : ℝ) * ((a j : ℝ) + a k) ≤ dist x y)
    (ν : ProbabilityMeasure Z) (hbd : ∀ j, (ν : Measure Z) (sphere (z j) (r j)) = 0) :
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) ρ hρ).map (e i))
      atTop (𝓝 ν) →
    let C : ℝ≥0 := A + 4 * A * ξ / c
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∃ u : M i → ℝ,
      (∀ x y, edist (u x) (u y) ≤ (C : ℝ≥0∞) * riemannianEDistOf (g i) x y) ∧
      (∀ x : riemannianClosedBallOf (g i) (o i) ρ,
        |u x - F (e i x)| ≤ 4 * (A : ℝ) * ξ * Rmax) ∧
      (∫ x in riemannianBallOf (g i) (o i) ρ, normGradSqFun (g i) u x
        ∂riemannianVolumeMeasure I (M i) (g i)) /
        (riemannianVolumeMeasure I (M i) (g i)).real (riemannianBallOf (g i) (o i) ρ) ≤
      (∑ j, (K j : ℝ) ^ 2 * (ν : Measure Z).real (ball (z j) (r j))) +
        (C : ℝ) ^ 2 * (ν : Measure Z).real (⋃ j, ball (z j) (r j))ᶜ + ε := by
  classical
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hν C ε hε
  have hsmall : ∀ᶠ i in atTop, ∀ j, hausdorffDist (range (e i)) (S : Set Z) ≤ (ξ : ℝ) * a j := by
    apply eventually_all.mpr
    intro j
    have hp : (0 : ℝ) < ξ * a j := mul_pos hξ (ha j)
    filter_upwards [hHaus.eventually (gt_mem_nhds hp)] with i hi using hi.le
  have hmargin : ∀ᶠ i in atTop, ∀ j, r j + hausdorffDist (range (e i)) (S : Set Z) ≤ R j := by
    apply eventually_all.mpr
    intro j
    filter_upwards [hHaus.eventually (gt_mem_nhds (sub_pos.mpr (hrR j)))] with i hi
    linarith
  have hfront (j : ι) : (ν : Measure Z) (frontier (ball (z j) (r j))) = 0 :=
    measure_mono_null frontier_ball_subset_sphere (hbd j)
  have hcost := tendsto_finite_patch_energy_cost hν (fun j => ball (z j) (r j)) hfront
    (fun j => (K j : ℝ)) (tendsto_const_nhds (x := (C : ℝ)))
  filter_upwards [hsmall, hmargin, hcost.eventually (gt_mem_nhds (by linarith :
    (∑ j, (K j : ℝ) ^ 2 * (ν : Measure Z).real (ball (z j) (r j))) +
      (C : ℝ) ^ 2 * (ν : Measure Z).real (⋃ j, ball (z j) (r j))ᶜ <
    (∑ j, (K j : ℝ) ^ 2 * (ν : Measure Z).real (ball (z j) (r j))) +
      (C : ℝ) ^ 2 * (ν : Measure Z).real (⋃ j, ball (z j) (r j))ᶜ + ε))] with i hi hj hk
  let p : riemannianClosedBallOf (g i) (o i) ρ := ⟨o i, by
    change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal ρ
    rw [riemannianEDistOf_self]
    exact bot_le⟩
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded
    (show (range (e i)).Nonempty from ⟨e i p, mem_range_self p⟩) S.nonempty
    (isCompact_univ.isBounded.subset (subset_univ _)) S.isCompact.isBounded
  obtain ⟨u, hu, hclose, henergy⟩ := exists_intrinsic_adaptive_patch_energy_transplant
    (g i) (hg i) (o i) hρ (e i) (he i) hF hc hξ S.isCompact S.nonempty hfin z r R a K
    ha hamax hKA hi hj hcoarse hsep
  exact ⟨u, hu, hclose, henergy.trans hk.le⟩
end DifferentialGeometry
