/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceMassLowerBound
import RicciFlow.Bamler.MetricFlow.EuclideanFlowTangentLimitExample
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealizationExamples

/-!
# Examples for the mass lower bound at the chart centre

Non-vacuity and consumers of `MetricFlowPair.exists_measure_ball_ge_of_isHCenter` and
`Lemma923Map.Realization.exists_eventually_le_measure_ball_slice_center` (module
`SmoothConvergenceMassLowerBound`).

- `gaussPair_exists_measure_ball_ge`: the ball-mass bound about `H`-centres on the Euclidean flow
  of `ℝⁿ` with a Gaussian conjugate heat kernel (`EuclideanTangentLimit.gaussPair`), with the
  centres supplied by `4n`-concentration (journal Example 3.48).
- `exists_isGoodTime_le_measure_ball`: an abstract consumer of the mass bound: for every
  realization and `ρ > 0` there are `m > 0` and one good time `w < t(x_∞)` at which the
  conjugate heat measures of the balls `B(x_k(w), ρ)` are eventually at least `m` (the good times
  are dense in the window).
- `pointRealization_exists_eventually_le_measure_ball`,
  `pointRealization_exists_isGoodTime_le_measure_ball`: both on the `0`-dimensional realization
  `Lemma923Map.Examples.pointRealization` (module `Lemma923MapRealizationExamples`) of the static
  point in the constant one-point sequence.
-/

open Set Filter MeasureTheory Topology Metric
open DifferentialGeometry RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

universe u v w

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.MassLowerBoundExamples

open MetricFlowPair MetricFlowPair.EuclideanTangentLimit

/-! ### The ball-mass bound on the Gaussian pair -/

/-- **Ball mass about the `H`-centres of the origin of `ℝⁿ`.** For the Euclidean flow of `ℝⁿ` over
`[-1, 0]` with the Gaussian conjugate heat kernel of the origin at time `1` (`gaussPair n none`,
`4n`-concentrated), for every `ρ > 0` there are `m > 0` and `δ > 0` such that at every time
`s ∈ (-δ, 0]` some ball of radius `ρ` carries mass at least `m`: the ball about an `H`-centre, at
`s`, of the origin at time `0`. -/
theorem gaussPair_exists_measure_ball_ge (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ m : ℝ≥0∞, 0 < m ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ s : (gaussPair n none).times, -(s : ℝ) < δ →
      ∃ z : (gaussPair n none).flow.Slice s,
        m ≤ ((gaussPair n none).conjugate.probability s : Measure _) (ball z ρ) := by
  obtain ⟨m, hm, δ, hδ, h⟩ := (gaussPair n none).exists_measure_ball_ge_of_isHCenter (4 * n)
    ⟨0, zero_mem_gaussPair_times n none⟩ (0 : EuclideanSpace ℝ (Fin n)) hρ
  refine ⟨m, hm, δ, hδ, fun s hsδ => ?_⟩
  have hsT : s ≤ ⟨0, zero_mem_gaussPair_times n none⟩ := s.2.2
  obtain ⟨z, hz⟩ := (gaussPair n none).flow.exists_isHCenter (gaussPair_isHConcentrated n none)
    s _ hsT (0 : EuclideanSpace ℝ (Fin n))
  exact ⟨z, h s hsT (by change (0 : ℝ) - s < δ; linarith) z hz⟩

/-! ### An abstract consumer of the mass bound -/

section Consumer

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ} {H : ℝ≥0}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : ℕ → Type w} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold 𝓘(ℝ, E) ∞ (M i)] [∀ i, T2Space (M i)]
  {g : ∀ i, ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) (M i)} {y : ∀ i, M i} {s t r R : ℝ}
  {hst : s < t} {L : LocalFlowLimit g y hst r R} {τ : ℕ → ℝ} {xInf : (P none).flow.SpaceTime}
  {xs : ∀ n : ℕ, (P (some n)).flow.SpaceTime}

/-- **A good time with a uniform mass lower bound.** For a realization of the maps `φ_k` of the
proof of Lemma 9.23 and `ρ > 0` there are `m > 0` and a good time `w < t(x_∞)` at which, eventually,
the conjugate heat measures of the balls `B(x_k(w), ρ)` about the chart points of the centre are
at least `m`: `Realization.exists_eventually_le_measure_ball_slice_center` at a good time of
`(t(x_∞) - δ, t(x_∞))`, which exists because the good times are dense in the window
(`Realization.exists_countable_dense_isGoodTime`). -/
theorem exists_isGoodTime_le_measure_ball (D : Realization P C J H L τ xInf xs) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ m : ℝ≥0∞, 0 < m ∧ ∃ w, ∃ hg : D.IsGoodTime w, w < (xInf.time : ℝ) ∧ ∀ᶠ k in atTop,
      m ≤ ((P (some (D.idx k))).conjugate.probability ⟨w, D.times_some k hg.1⟩ : Measure _)
        (ball (D.slice k hg.1 ⟨L.center, L.center_mem⟩) ρ) := by
  obtain ⟨m, hm, δ, hδ, h⟩ := D.exists_eventually_le_measure_ball_slice_center hρ
  obtain ⟨Q, -, hQ, hdense⟩ := D.exists_countable_dense_isGoodTime
  have hlo := D.time_mem.1
  have hhi := D.time_mem.2
  have ha₁ := le_max_left D.lo ((xInf.time : ℝ) - δ)
  have ha₂ := le_max_right D.lo ((xInf.time : ℝ) - δ)
  have haT : max D.lo ((xInf.time : ℝ) - δ) < xInf.time := max_lt hlo (by linarith)
  obtain ⟨w, hw, hwQ⟩ := mem_closure_iff.1
    (hdense (show (max D.lo ((xInf.time : ℝ) - δ) + xInf.time) / 2 ∈ Ioo D.lo D.hi from
      ⟨by linarith, by linarith⟩)) (Ioo (max D.lo ((xInf.time : ℝ) - δ)) xInf.time) isOpen_Ioo
    ⟨by linarith, by linarith⟩
  exact ⟨m, hm, w, hQ w hwQ, hw.2, h w (hQ w hwQ) hw.2 (by linarith [hw.1])⟩

end Consumer

/-! ### The `0`-dimensional realization -/

open Examples

/-- **The mass bound on the `0`-dimensional realization** `pointRealization` (the constant
one-point sequence, the static point `ℝ⁰`, `t(x_∞) = 0`):
`Realization.exists_eventually_le_measure_ball_slice_center` with its quantifiers instantiated. -/
theorem pointRealization_exists_eventually_le_measure_ball {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ m : ℝ≥0∞, 0 < m ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ w (hg : pointRealization.IsGoodTime w), w < 0 →
      0 - w < δ → ∀ᶠ k in atTop,
        m ≤ (pointPair.conjugate.probability ⟨w, pointRealization.times_some k hg.1⟩ : Measure _)
          (ball (pointRealization.slice k hg.1 ⟨pointLimit.center, pointLimit.center_mem⟩) ρ) :=
  pointRealization.exists_eventually_le_measure_ball_slice_center hρ

/-- **A good time with a uniform mass lower bound on the `0`-dimensional realization**
(`exists_isGoodTime_le_measure_ball` for `pointRealization`): there are `m > 0` and a good time
`w < 0` at which the point masses of the balls `B(x_k(w), ρ)` are eventually at least `m`. -/
theorem pointRealization_exists_isGoodTime_le_measure_ball {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ m : ℝ≥0∞, 0 < m ∧ ∃ w, ∃ hg : pointRealization.IsGoodTime w, w < 0 ∧ ∀ᶠ k in atTop,
      m ≤ (pointPair.conjugate.probability ⟨w, pointRealization.times_some k hg.1⟩ : Measure _)
        (ball (pointRealization.slice k hg.1 ⟨pointLimit.center, pointLimit.center_mem⟩) ρ) :=
  exists_isGoodTime_le_measure_ball pointRealization hρ

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.MassLowerBoundExamples
