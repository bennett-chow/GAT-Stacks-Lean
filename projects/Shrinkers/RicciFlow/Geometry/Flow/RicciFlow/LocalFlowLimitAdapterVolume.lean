/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.LocalFlowLimitAdapter
import DifferentialGeometry.Geometry.Measure.BallMetricLocality

/-!
# All-centre volume bounds for the local flow-limit adapter

The engine behind `RicciFlow.Geometry.LocalFlowLimitAdapter.exists_localFlowLimit_of_solutions`
asks for an **all-centre** volume lower bound `|B_{g}(x, a)| ≥ κ aⁿ` at one scale `a`, for every
centre `x` of a closed ball `B̄_g(y, r)`. Bamler's Definition 9.20 gives a **single-ball** bound
`|B(x_i, r)| ≥ α` at the centre `x_i` and the base time `t(x_i)`.

## Main results

- `isOpen_riemannianBallOf`: Riemannian balls are open.
- `riemannianBallOf_subset_of_mem`: a ball of radius `a/2` about a point of `B(x, a/2)` lies in
  `B(x, a)`.
- `exists_uniform_volume_ball_lower_of_isCompact`: **all-centre volume bound on a compact set.**
  For every compact `K` and every `a > 0` there is `c > 0` with `|B_g(x, a)| ≥ c` for every
  `x ∈ K` (a finite cover by balls of radius `a/2`; Riemannian volume charges nonempty open sets).
- `exists_allCentre_volume_of_isCompact`: the same in the engine's normalised form
  `ofReal (κ aⁿ) ≤ |B_g(x, a)|`, `κ > 0`, for the centres of a compact closed ball.

The compact form is exact but its constant depends on the metric; it serves the non-vacuity
examples. The **uniform** passage from Bamler's single-ball bound to the engine's terminal-time
all-centre bound, with constants depending only on `n`, `r` and `α`, is
`allCentre_volume_of_isCompact_closure` (local Bishop–Gromov, `LocalFlowLimitAdapterBishopGromov`)
and `allCentre_volume_ballSolution` (comparison of times, `LocalFlowLimitAdapterTerminal`).
-/

open Set Filter TopologicalSpace
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RicciFlow.Geometry.LocalFlowLimitAdapter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]

/-- **Riemannian balls are open.** -/
theorem isOpen_riemannianBallOf (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) (x : N) (a : ℝ) :
    IsOpen (riemannianBallOf g x a) :=
  isOpen_lt (by unfold riemannianEDistOf; exact Geometry.Riemannian.continuous_riemannianEDist g x)
    continuous_const

omit [FiniteDimensional ℝ E] [T2Space N] in
/-- A ball of radius `a/2` about a point of `B(x, a/2)` lies in `B(x, a)`. -/
theorem riemannianBallOf_subset_of_mem (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) {x z : N} {a : ℝ}
    (ha : 0 ≤ a) (hz : x ∈ riemannianBallOf g z (a / 2)) :
    riemannianBallOf g z (a / 2) ⊆ riemannianBallOf g x a := by
  intro w hw
  change riemannianEDistOf g x w < ENNReal.ofReal a
  have hxz : riemannianEDistOf g x z < ENNReal.ofReal (a / 2) := by
    rw [riemannianEDistOf_comm]
    exact hz
  calc riemannianEDistOf g x w ≤ riemannianEDistOf g x z + riemannianEDistOf g z w :=
        riemannianEDistOf_triangle g x z w
    _ < ENNReal.ofReal (a / 2) + ENNReal.ofReal (a / 2) := ENNReal.add_lt_add hxz hw
    _ = ENNReal.ofReal a := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
        ring_nf

variable [SigmaCompactSpace N]

/-- **All-centre volume bound on a compact set.** For every compact `K` and every `a > 0` there
is `c > 0` such that `|B_g(x, a)| ≥ c` for every centre `x ∈ K`. -/
theorem exists_uniform_volume_ball_lower_of_isCompact (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    {K : Set N} (hK : IsCompact K) {a : ℝ} (ha : 0 < a) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ x ∈ K,
      c ≤ riemannianVolumeMeasure 𝓘(ℝ, E) N g (riemannianBallOf g x a) := by
  classical
  have hpos : (riemannianVolumeMeasure 𝓘(ℝ, E) N g).IsOpenPosMeasure :=
    riemannianVolumeMeasure_isOpenPosMeasure g
  obtain ⟨s, hsK, hcover⟩ := hK.elim_nhds_subcover (fun z => riemannianBallOf g z (a / 2))
    fun z _ => (isOpen_riemannianBallOf g z (a / 2)).mem_nhds
      (by
        change riemannianEDistOf g z z < _
        rw [riemannianEDistOf_self]
        exact ENNReal.ofReal_pos.2 (by linarith))
  by_cases hs : s.Nonempty
  · refine ⟨s.inf' hs fun z => riemannianVolumeMeasure 𝓘(ℝ, E) N g (riemannianBallOf g z (a / 2)),
      ?_, fun x hx => ?_⟩
    · rw [Finset.lt_inf'_iff]
      intro z _
      refine (isOpen_riemannianBallOf g z (a / 2)).measure_pos _ ⟨z, ?_⟩
      change riemannianEDistOf g z z < _
      rw [riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.2 (by linarith)
    · obtain ⟨z, hzs, hxz⟩ := mem_iUnion₂.1 (hcover hx)
      exact (Finset.inf'_le _ hzs).trans
        (MeasureTheory.measure_mono (riemannianBallOf_subset_of_mem g ha.le hxz))
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    obtain ⟨z, hzs, -⟩ := mem_iUnion₂.1 (hcover hx)
    exact absurd ⟨z, hzs⟩ hs

/-- **All-centre volume bound on a compact set, in the engine's form**: for every compact `K` and
every `a > 0` there is `κ > 0` with `ofReal (κ aⁿ) ≤ |B_g(x, a)|`, `n = finrank E`, for every centre
`x ∈ K`. -/
theorem exists_allCentre_volume_of_isCompact (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) {K : Set N}
    (hK : IsCompact K) {a : ℝ} (ha : 0 < a) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ x ∈ K,
      ENNReal.ofReal (κ * a ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure 𝓘(ℝ, E) N g (riemannianBallOf g x a) := by
  obtain ⟨c, hc, hcK⟩ := exists_uniform_volume_ball_lower_of_isCompact g hK ha
  have hm : 0 < (min c 1).toReal :=
    ENNReal.toReal_pos (lt_min hc one_pos).ne' (ne_top_of_le_ne_top ENNReal.one_ne_top
      (min_le_right _ _))
  have han : 0 < a ^ Module.finrank ℝ E := pow_pos ha _
  refine ⟨(min c 1).toReal / a ^ Module.finrank ℝ E, div_pos hm han, fun x hx => ?_⟩
  rw [div_mul_cancel₀ _ han.ne', ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top
    (min_le_right _ _))]
  exact (min_le_left _ _).trans (hcK x hx)

end RicciFlow.Geometry.LocalFlowLimitAdapter

end
