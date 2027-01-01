/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.HausdorffCollarAgreement
import CheegerColdingNaber.Geometry.Metric.IntrinsicRealizationExtension
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-! Actual intrinsic competitors transported from a compact limit boundary class. -/
noncomputable section
open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

/-- A Lipschitz target competitor agreeing with the limit function outside
an inner radius r<1 produces actual globally intrinsic Lipschitz competitors
on every source manifold. Their boundary mismatch tends uniformly to zero on
the explicit collar B1 minus B((1+r)/2). Interior agreement is not assumed. -/
theorem exists_intrinsic_lipschitz_collar_transplant
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i)) (o : ∀ i, M i)
    {Z : Type*} [MetricSpace Z] [CompactSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) 1 → Z)
    (he : ∀ i x y, edist (e i x) (e i y) = riemannianEDistOf (g i) (x : M i) (y : M i))
    (S : TopologicalSpace.NonemptyCompacts Z) (O : Z)
    (hcenter : Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal 1
      rw [riemannianEDistOf_self]
      exact bot_le⟩) atTop (𝓝 O))
    (hHaus : Tendsto (fun i => hausdorffDist (range (e i)) (S : Set Z)) atTop (𝓝 0))
    {F H₀ : Z → ℝ} {A B : ℝ≥0} (hF : LipschitzWith A F) (hH : LipschitzWith B H₀)
    {r : ℝ} (hr : r < 1)
    (hag : ∀ z ∈ (S : Set Z), r ≤ dist O z → F z = H₀ z)
    (u : ∀ i, M i → ℝ)
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) 1, |u i x - H₀ (e i x)| < ε) :
    ∃ f : ∀ i, M i → ℝ,
      (∀ i x y, edist (f i x) (f i y) ≤ (A : ℝ≥0∞) * riemannianEDistOf (g i) x y) ∧
      (∀ i (x : riemannianClosedBallOf (g i) (o i) 1), f i x = F (e i x)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
        ∀ x ∈ riemannianBallOf (g i) (o i) 1 \
          riemannianBallOf (g i) (o i) ((1 + r) / 2), |f i x - u i x| < ε := by
  classical
  choose f hf heq using fun i =>
    exists_intrinsic_lipschitz_extension_of_realization (g i) (e i) (he i) hF
  refine ⟨f, hf, heq, ?_⟩
  let c (i : ℕ) : riemannianClosedBallOf (g i) (o i) 1 := ⟨o i, by
    change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal 1
    rw [riemannianEDistOf_self]
    exact bot_le⟩
  let d (i : ℕ) := hausdorffDist (range (e i)) (S : Set Z)
  have hbase : Tendsto (fun i => dist O (e i (c i))) atTop (𝓝 0) := by
    simpa only [dist_self] using (tendsto_const_nhds (x := O)).dist hcenter
  have hsum : Tendsto (fun i => dist O (e i (c i)) + d i) atTop (𝓝 0) := by
    simpa only [add_zero] using hbase.add hHaus
  have hmargin : ∀ᶠ i in atTop, dist O (e i (c i)) + d i < (1 - r) / 2 :=
    hsum.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < (1 - r) / 2))
  have herror : Tendsto (fun i => ((A : ℝ) + B) * d i) atTop (𝓝 0) := by
    simpa only [mul_zero] using hHaus.const_mul ((A : ℝ) + B)
  intro ε hε
  filter_upwards [hmargin, herror.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2)),
    hclose (ε / 2) (by positivity)] with i hmi hei hui
  intro x hx
  have hxc : x ∈ riemannianClosedBallOf (g i) (o i) 1 :=
    (show riemannianEDistOf (g i) (o i) x < ENNReal.ofReal 1 from hx.1).le
  let y : riemannianClosedBallOf (g i) (o i) 1 := ⟨x, hxc⟩
  have hlow : (1 + r) / 2 ≤ dist (e i (c i)) (e i y) := by
    have hh : ENNReal.ofReal ((1 + r) / 2) ≤ riemannianEDistOf (g i) (o i) x :=
      not_lt.mp hx.2
    rw [← he i (c i) y, edist_dist] at hh
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hh
  have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded
    (show (range (e i)).Nonempty from ⟨e i y, mem_range_self y⟩) S.nonempty
    (isCompact_univ.isBounded.subset (subset_univ _)) S.isCompact.isBounded
  have hFH := hF.abs_sub_le_hausdorffDist_of_agree_outside hH S.isCompact S.nonempty
    hfin (mem_range_self y) hag (show r + dist O (e i (c i)) + d i ≤
      dist (e i (c i)) (e i y) by linarith)
  rw [heq i y]
  have hHu : |H₀ (e i y) - u i x| < ε / 2 := by
    change |H₀ (e i y) - u i y| < ε / 2
    rw [abs_sub_comm]
    exact hui y
  calc
    |F (e i y) - u i x| ≤ |F (e i y) - H₀ (e i y)| + |H₀ (e i y) - u i x| :=
      abs_sub_le _ _ _
    _ < ε := by linarith
end DifferentialGeometry
