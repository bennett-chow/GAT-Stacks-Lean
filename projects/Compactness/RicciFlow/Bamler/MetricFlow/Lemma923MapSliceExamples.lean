/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923MapSlice
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealizationExamples
import RicciFlow.Geometry.Metric.EuclideanDistance

/-!
# Non-vacuity of Claim 9.23.3 and of the limit maps

Examples for `Lemma923MapSlice` (Bamler, *Compactness theory of the space of super Ricci flows*,
Inventiones 2023, proof of Lemma 9.23, Claim 9.23.3), with the conclusions used.

- `pointRealization_massPos`: the mass hypothesis `Realization.MassPos` holds for the
  `0`-dimensional realization `pointRealization` of `Lemma923MapRealizationExamples` (every ball of
  a one-point slice has full mass), so `Realization.exists_limitMap` applies:
  `pointRealization_exists_limitMap` gives limit maps on a nonempty countable dense set of good
  times, each injective (from the embedding conclusion).
- `euclidean_exists_subseq_tendsto_isometry_short`: the abstract form of steps (2)–(4) of
  Claim 9.23.3 (`exists_subseq_tendsto_isometry_short`) in a positive-dimensional situation: the
  constant sequence of the identity of the Euclidean plane on the unit ball, with the flat metric.
  Its limit map is the inclusion of the ball, read off from the uniform convergence.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

/-! ### The `0`-dimensional realization -/

/-- **The mass hypothesis of Claim 9.23.3 holds for `pointRealization`**: the slices are points,
so every ball has full conjugate heat measure. -/
theorem pointRealization_massPos : pointRealization.MassPos := by
  intro w hw p _ ρ hρ
  refine ⟨1, one_pos, Eventually.of_forall fun k => ?_⟩
  have : Subsingleton (pointPair.flow.Slice ⟨w, pointRealization.times_some k hw⟩) :=
    inferInstanceAs (Subsingleton PUnit)
  have hball : Metric.ball (pointRealization.slice k hw p) ρ = univ :=
    eq_univ_of_forall fun z => by
      rw [Metric.mem_ball, Subsingleton.elim z (pointRealization.slice k hw p), dist_self]
      exact hρ
  rw [hball, measure_univ]

/-- **The limit maps of `pointRealization` exist** (`Realization.exists_limitMap`), on a nonempty
countable dense set of good times, and each of them is injective (it is an embedding). -/
theorem pointRealization_exists_limitMap :
    ∃ Φ : LimitMap pointRealization, Φ.Q.Countable ∧ Φ.Q.Nonempty ∧
      ∀ w (hw : w ∈ Φ.Q), Function.Injective (Φ.map w hw) := by
  obtain ⟨Φ⟩ := pointRealization.exists_limitMap pointRealization_massPos
  refine ⟨Φ, Φ.countable_Q, ?_, fun w hw => (Φ.isEmbedding w hw).injective⟩
  by_contra hQ
  have h0 := Φ.dense (show (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) by norm_num)
  rw [not_nonempty_iff_eq_empty.1 hQ, closure_empty] at h0
  exact h0

/-! ### The flat plane -/

/-- The Euclidean plane. -/
local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The flat metric is positive semidefinite. -/
private theorem euclideanMetric_inner_self_nonneg (x : ℝ²) (v : TangentSpace 𝓘(ℝ, ℝ²) x) :
    0 ≤ (euclideanMetric (E := ℝ²)).inner x v v := by
  by_cases hv : v = 0
  · rw [hv, map_zero]
  · exact ((euclideanMetric (E := ℝ²)).pos x v hv).le

/-- **The abstract Claim 9.23.3 in the flat plane**: for the constant sequence of the identity of
`ℝ²` on the unit ball, with the flat metric, `exists_subseq_tendsto_isometry_short` gives a limit
map, which is the inclusion of the ball (by the uniform convergence) and is an isometry at short
range and an embedding. -/
theorem euclidean_exists_subseq_tendsto_isometry_short :
    ∃ f : Metric.ball (0 : ℝ²) 1 → ℝ², (∀ p, f p = p) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ p q : Metric.ball (0 : ℝ²) 1, edist (f p) (f q) < ENNReal.ofReal δ →
        edist (f p) (f q) = riemannianEDistOf (euclideanMetric (E := ℝ²)) (p : ℝ²) q) ∧
      Topology.IsEmbedding f := by
  have hconv : ∀ K : Set ℝ², IsCompact K → ∀ ε : ℝ, 0 < ε → ∀ᶠ _j : ℕ in atTop, ∀ x ∈ K,
      ∀ v : TangentSpace 𝓘(ℝ, ℝ²) x,
        (1 - ε) * (euclideanMetric (E := ℝ²)).inner x v v ≤
            (euclideanMetric (E := ℝ²)).inner x v v ∧
          (euclideanMetric (E := ℝ²)).inner x v v ≤
            (1 + ε) * (euclideanMetric (E := ℝ²)).inner x v v :=
    fun _ _ ε hε => Eventually.of_forall fun _ x _ v => by
      have h := euclideanMetric_inner_self_nonneg x v
      constructor <;> nlinarith
  obtain ⟨ρ', -, f, hf, -, hiso, hemb⟩ := exists_subseq_tendsto_isometry_short
    (euclideanMetric (E := ℝ²)) (gs := fun _ => euclideanMetric (E := ℝ²)) hconv
    Metric.isBounded_ball.isCompact_closure isometry_id (G := fun _ => id)
    (Eventually.of_forall fun _ p q => by
      rw [RicciFlow.Geometry.riemannianEDistOf_euclideanMetric]
      rfl)
    one_pos
    (Eventually.of_forall fun _ p _ q _ _ => by
      rw [RicciFlow.Geometry.riemannianEDistOf_euclideanMetric]
      rfl)
    fun p _ _ _ => ⟨id, strictMono_id, p, tendsto_const_nhds⟩
  have hid (p : Metric.ball (0 : ℝ²) 1) : f p = p := by
    refine dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    obtain ⟨j, hj⟩ := (hf {(p : ℝ²)} (singleton_subset_iff.2 p.2) isCompact_singleton ε hε).exists
    have h := hj p rfl
    rw [dist_comm] at h
    exact (le_of_lt h).trans (by simp)
  exact ⟨f, hid, hiso, hemb⟩

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

end
