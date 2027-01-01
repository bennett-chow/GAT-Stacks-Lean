/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.SharpRealizationLimit
import CheegerColdingNaber.Geometry.Metric.RealizationUniformError

/-! Sharp restriction bounds for already converging actual Riemannian realizations. -/
noncomputable section
open Bundle Manifold Set Filter Metric
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Actual source Lipschitz constants tending to L and qualitative uniform
realization convergence imply the sharp L-Lipschitz restriction on the actual
Hausdorff limit. No supplied error rate is required. -/
theorem lipschitzOnWith_of_intrinsic_uniform_limit
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, ConnectedSpace (M i)]
    [∀ i, SigmaCompactSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i) (R : ℕ → ℝ)
    (u : ∀ i, M i → ℝ)
    (hu : ∀ i, ContinuousOn (u i) (riemannianClosedBallOf (g i) (o i) (R i)))
    {C : ℕ → ℝ≥0} {L : ℝ≥0} (hC : Tendsto (fun i => (C i : ℝ)) atTop (𝓝 (L : ℝ)))
    (hLip : ∀ i x y, x ∈ riemannianClosedBallOf (g i) (o i) (R i) →
      y ∈ riemannianClosedBallOf (g i) (o i) (R i) →
      edist (u i x) (u i y) ≤ (C i : ℝ≥0∞) * riemannianEDistOf (g i) x y)
    {Z : Type*} [MetricSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) (R i) → Z)
    (he : ∀ i x y, edist (e i x) (e i y) = riemannianEDistOf (g i) (x : M i) (y : M i))
    {F : Z → ℝ} {A : ℝ≥0} (hF : LipschitzWith A F)
    (S : TopologicalSpace.NonemptyCompacts Z)
    (hHaus : Tendsto (fun i => hausdorffDist (range (e i)) (S : Set Z)) atTop (𝓝 0))
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ∀ x : riemannianClosedBallOf (g i) (o i) (R i),
        |u i x - F (e i x)| < ε) : LipschitzOnWith L F (S : Set Z) := by
  obtain ⟨τ, _, hτ, herr⟩ := exists_uniform_realization_error M g hg o R u hu e he
    hF.continuous (by simpa only [abs_sub_comm] using hclose)
  let X (i : ℕ) := riemannianClosedBallOf (g i) (o i) (R i)
  let : ∀ i, Nonempty (X i) := fun i => ⟨⟨o i, by
    change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal (R i)
    rw [riemannianEDistOf_self]
    exact bot_le⟩⟩
  have himage (i : ℕ) : IsCompact (range (e i)) := by
    let : LocallyCompactSpace H := I.locallyCompactSpace
    let : LocallyCompactSpace (M i) := ChartedSpace.locallyCompactSpace H (M i)
    let : RegularSpace (M i) := inferInstance
    let : PseudoMetricSpace (M i) := (g i).toPseudoMetricSpace
    let : CompactSpace (X i) := isCompact_iff_compactSpace.mp
      ((hg i).closedEBall_isCompact (o i) (R i))
    have hiso : Isometry (e i) := fun x y => he i x y
    exact isCompact_range hiso.continuous
  have hsource (i : ℕ) (x y : X i) :
      |u i x - u i y| ≤ (C i : ℝ) * dist (e i x) (e i y) := by
    have hh := hLip i x y x.property y.property
    rw [← he i x y] at hh
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (C i).coe_nonneg] at hh
    simpa only [Real.dist_eq] using
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (C i).coe_nonneg dist_nonneg)).mp hh
  exact hF.lipschitzOnWith_of_sharp_realization_limit e himage
    (fun _ => range_nonempty _) S.isCompact S.nonempty hHaus (fun i x => u i x) hC hsource hτ
    (by simpa only [abs_sub_comm] using herr)
end DifferentialGeometry
