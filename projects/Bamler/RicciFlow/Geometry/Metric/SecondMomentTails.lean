/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Variance
import RicciFlow.MeasureTheory.MetricVarianceCenters
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-!
# Riemannian ball tails from actual second moments

Every distance and ball uses the explicitly supplied metric. The sequence
may have varying underlying compact manifolds. An eventual moment bound
requires no replacement or extension of the initial source geometries.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open scoped Topology ContDiff ENNReal

namespace DifferentialGeometry

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Single

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual second-moment bound controls the complement of an open
Riemannian ball, with no positivity requirement on the moment budget. -/
theorem measure_compl_riemannianBall_le_of_secondMoment_le
    (g : SmoothRiemannianMetric I M) (μ : ProbabilityMeasure M) (z : M)
    {C R : ℝ} (hR : 0 < R)
    (hm : (∫ y, (riemannianEDistOf g z y).toReal ^ 2 ∂(μ : Measure M)) ≤ C) :
    (μ : Measure M) (riemannianBallOf g z R)ᶜ ≤ ENNReal.ofReal (C / R ^ 2) := by
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := MetricSpace.ofT0PseudoMetricSpace M
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  have he : riemannianBallOf g z R = Metric.ball z R := by
    ext y
    change edist z y < ENNReal.ofReal R ↔ dist y z < R
    rw [edist_lt_ofReal, dist_comm]
  rw [he, ← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  exact (real_measure_compl_ball_le_secondMoment_div μ z hR).trans
    (div_le_div_of_nonneg_right hm (sq_nonneg R))

end Single

section Sequence

variable {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, CompactSpace (M i)] [∀ i, PreconnectedSpace (M i)]

private local instance (i : ℕ) : MeasurableSpace (M i) := borel (M i)
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩

/-- A single eventual second-moment budget supplies uniform ball tails for
varying actual Riemannian spaces and probabilities. The radius is positive,
the budget may be zero, and no initial source is altered. -/
theorem exists_eventual_riemannian_ball_tail_of_secondMoment_le
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (μ : ∀ i, ProbabilityMeasure (M i)) (z : ∀ i, M i)
    {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ᶠ i in atTop,
      (∫ y, (riemannianEDistOf (g i) (z i) y).toReal ^ 2 ∂(μ i : Measure (M i))) ≤ C) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ᶠ i in atTop,
      (μ i : Measure (M i)) (riemannianBallOf (g i) (z i) R)ᶜ ≤ ε := by
  intro ε hε
  by_cases htop : ε = ⊤
  · subst ε
    exact ⟨1, zero_lt_one, Eventually.of_forall fun _ => le_top⟩
  have he : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
  let R := Real.sqrt (C / ε.toReal) + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hs : C / ε.toReal ≤ R ^ 2 := by
    have hh := Real.sq_sqrt (div_nonneg hC he.le)
    have hn := Real.sqrt_nonneg (C / ε.toReal)
    dsimp [R]
    nlinarith
  have hdiv : C / R ^ 2 ≤ ε.toReal := by
    apply (div_le_iff₀ (sq_pos_of_pos hR)).mpr
    have hh := (div_le_iff₀ he).mp hs
    nlinarith
  refine ⟨R, hR, ?_⟩
  filter_upwards [hm] with i hi
  exact (measure_compl_riemannianBall_le_of_secondMoment_le (g i) (μ i) (z i) hR hi).trans
    ((ENNReal.ofReal_le_ofReal hdiv).trans_eq (ENNReal.ofReal_toReal htop))

end Sequence
end DifferentialGeometry
