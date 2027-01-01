/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.UniformVaryingMajorant
import CheegerColdingNaber.Geometry.Metric.IntrinsicRealizationExtension
import CheegerColdingNaber.Geometry.Measure.BallProbability

/-! Actual all-index uniform errors on realized Riemannian closed balls. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology NNReal ENNReal
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- Uniform convergence through actual isometric closed-ball realizations gives
an all-index nonnegative vanishing error. Individual bounds are obtained from
compactness and continuity, so no extra boundedness premise is needed. -/
theorem exists_uniform_realization_error
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, ConnectedSpace (M i)]
    [∀ i, SigmaCompactSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (R : ℕ → ℝ)
    (u : ∀ i, M i → ℝ)
    (hu : ∀ i, ContinuousOn (u i) (riemannianClosedBallOf (g i) (o i) (R i)))
    {Z : Type*} [PseudoMetricSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) (R i) → Z)
    (he : ∀ i x y, edist (e i x) (e i y) = riemannianEDistOf (g i) (x : M i) (y : M i))
    {F : Z → ℝ} (hF : Continuous F)
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x, |F (e i x) - u i x| < ε) :
    ∃ δ : ℕ → ℝ, (∀ i, 0 ≤ δ i) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ i x, |F (e i x) - u i x| ≤ δ i := by
  let X (i : ℕ) := ↥(riemannianClosedBallOf (g i) (o i) (R i))
  let : ∀ i, Nonempty (X i) := fun i => ⟨⟨o i, by
    change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal (R i)
    rw [riemannianEDistOf_self]
    exact bot_le⟩⟩
  apply exists_nonneg_tendsto_zero_majorant X (fun i x => |F (e i x) - u i x|) _ hclose
  intro i
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace (M i) := ChartedSpace.locallyCompactSpace H (M i)
  let : RegularSpace (M i) := inferInstance
  let : PseudoMetricSpace (M i) := (g i).toPseudoMetricSpace
  let : CompactSpace (X i) := isCompact_iff_compactSpace.mp
    ((hg i).closedEBall_isCompact (o i) (R i))
  have heiso : Isometry (e i) := by
    intro x y
    exact he i x y
  have hc : Continuous (fun x : X i => |F (e i x) - u i x|) :=
    ((hF.comp heiso.continuous).sub (hu i).domRestrict).abs
  exact (isCompact_range hc).bddAbove
end DifferentialGeometry
