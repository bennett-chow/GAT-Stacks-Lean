/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealizationConstruct
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceExamples

/-!
# Non-vacuity of the chart geometry of the realization of Lemma 9.23

The hard fields of the realization built in `Lemma923MapRealizationConstruct` (the uniform room
`ρ₀` and the isometric lift of chart balls, Bamler, *Compactness theory of the space of super
Ricci flows*, Inventiones 2023, proof of Lemma 9.23) come from
`ChartFlowLimit.exists_room` and `ChartFlowLimit.riemannianEDistOf_pullback_eq`. Here they are
applied, in dimension `1`, to the local flow limit of the constant sequence of the static flat line
(`SmoothConvergence.Examples.flatLine`, which satisfies the bounds of Definition 9.20 by
`flatLine_bounds`), with their conclusions used: unlike the `0`-dimensional example of
`Lemma923MapRealizationExamples`, the lifted distances are nonzero.

- `flatLine_exists_room`: a neighbourhood `M'` of the centre, a radius `ρ₀ > 0` and, for all large
  `k` and every time `w ∈ [-1, 1]`, chart balls of radius `3ρ₀` about the images of the points of
  the closure of `M'` captured by the limit domain.
- `flatLine_exists_pullback_eq`: for all large `k` and every time `w ∈ [-1, 1]`, a point of the
  limit domain at distance exactly `ρ₀/2 > 0` from the centre for the pulled-back metric at time
  `w` (the lift of the point `ρ₀/2` of the line).
- `flatLine_exists_pullback_pos`: the flat line has such a local flow limit.
- `exists_realization_countable_dense_isGoodTime`: the realization produced from a witness and the
  chart window (`Witness.exists_realization_of_chartFlows_window`), whose charts have the dimension
  of the chart data, feeds the good-time API of `Lemma923MapRealization`.
-/

open Set Filter
open DifferentialGeometry DifferentialGeometry.Geometry
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.ConstructExamples

open SmoothConvergence.Examples

/-- The window `[t - r², t + r²]` of the flat line at scale `1` is `[-1, 1]`. -/
theorem flatLine_window : Icc (flatLine.time - 1 ^ 2) (flatLine.time + 1 ^ 2) = Icc (-1) 1 := by
  norm_num

/-- **Uniform room for the flat line.** For every local flow limit `L` of the constant sequence of
the static flat line (on unit base balls), there are a neighbourhood `M'` of the centre, `ρ₀ > 0`
and `N` such that, for `k ≥ N`, at every time `w ∈ [-1, 1]` and about the image of every point of
the closure of `M'`, the chart ball of radius `3ρ₀` lies in the image of the limit domain. -/
theorem flatLine_exists_room {α : ℝ} (hb : flatLine.Bounds 1 α)
    (L : ChartFlowLimit (fun _ : ℕ => flatLine) one_pos (terminalRadius 1 1 / 8)
      (3 * terminalRadius 1 1 / 2)) :
    ∃ space : Set L.domain, (⟨L.center, L.center_mem⟩ : L.domain) ∈ space ∧
      IsCompact (closure space) ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ N : ℕ, ∀ k ≥ N, ∀ w ∈ Icc (-1 : ℝ) 1,
        ∀ p ∈ closure space,
          riemannianBallOf (flatLine.metric w) (L.domainMap k p : EuclideanSpace ℝ (Fin 1))
            (3 * ρ₀) ⊆ range (fun q => (L.domainMap k q : EuclideanSpace ℝ (Fin 1))) := by
  obtain ⟨space, -, hsc, hcs, ρ₀, hρ₀, -, N, hroom⟩ :=
    ChartFlowLimit.exists_room (fun _ => hb) L (by have := terminalRadius_pos 1 one_pos; positivity)
  refine ⟨space, hcs, hsc, ρ₀, hρ₀, N, fun k hk w hw p hp => ?_⟩
  rw [← flatLine_window] at hw
  exact (hroom k hk w hw p hp).trans inter_subset_left

/-- **Nonzero lifted distances for the flat line.** For a local flow limit `L` of the constant
sequence of the static flat line there are `ρ₀ > 0` and `N` such that, for `k ≥ N` and every time
`w ∈ [-1, 1]`, some point of the limit domain is at distance exactly `ρ₀/2` from the centre for the
pulled-back metric `L.pullback k w`: the lift of the point `ρ₀/2` of the line
(`ChartFlowLimit.riemannianEDistOf_pullback_eq`). -/
theorem flatLine_exists_pullback_eq {α : ℝ} (hb : flatLine.Bounds 1 α)
    (L : ChartFlowLimit (fun _ : ℕ => flatLine) one_pos (terminalRadius 1 1 / 8)
      (3 * terminalRadius 1 1 / 2)) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∃ N : ℕ, ∀ k ≥ N, ∀ w ∈ Icc (-1 : ℝ) 1, ∃ q : L.domain,
      riemannianEDistOf (L.pullback k w) ⟨L.center, L.center_mem⟩ q =
        ENNReal.ofReal (ρ₀ / 2) := by
  obtain ⟨space, hcs, -, ρ₀, hρ₀, N, hroom⟩ := flatLine_exists_room hb L
  refine ⟨ρ₀, hρ₀, N, fun k hk w hw => ?_⟩
  set z : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (ρ₀ / 2) with hz
  have hdist : riemannianEDistOf (flatLine.metric w)
      (L.domainMap k ⟨L.center, L.center_mem⟩ : EuclideanSpace ℝ (Fin 1)) z =
        ENNReal.ofReal (ρ₀ / 2) := by
    rw [Lemma923Map.domainMap_center]
    change riemannianEDistOf (standardEuclideanMetric (EuclideanSpace ℝ (Fin 1))) 0 z = _
    rw [riemannianEDistOf_standardEuclideanMetric, edist_dist, dist_zero_left, hz,
      PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
  obtain ⟨q, -, hq⟩ := ChartFlowLimit.riemannianEDistOf_pullback_eq L k hρ₀
    ⟨L.center, L.center_mem⟩ (hroom k hk w hw _ (subset_closure hcs))
    (hdist.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hρ₀).2 (by linarith)))
  refine ⟨q, ?_⟩
  rw [← hdist, ← hq]
  norm_num

/-- **The flat line has a local flow limit with nonzero lifted distances**: for all large `k`, some
point of the limit domain is at positive distance from the centre for the pulled-back metric at
time `0`. -/
theorem flatLine_exists_pullback_pos :
    ∃ L : ChartFlowLimit (fun _ : ℕ => flatLine) one_pos (terminalRadius 1 1 / 8)
      (3 * terminalRadius 1 1 / 2), ∃ N : ℕ, ∀ k ≥ N, ∃ q : L.domain,
        0 < riemannianEDistOf (L.pullback k 0) ⟨L.center, L.center_mem⟩ q := by
  obtain ⟨α, hα, hb⟩ := flatLine_bounds
  obtain ⟨L⟩ := exists_localFlowLimit_of_chartFlows (fun _ => flatLine) one_pos hα fun _ => hb
  obtain ⟨ρ₀, hρ₀, N, h⟩ := flatLine_exists_pullback_eq hb L
  refine ⟨L, N, fun k hk => ?_⟩
  obtain ⟨q, hq⟩ := h k hk 0 ⟨by norm_num, by norm_num⟩
  exact ⟨q, by rw [hq]; exact ENNReal.ofReal_pos.2 (by linarith)⟩

/-! ### The realization from a witness feeds the good-time API -/

section Witness

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{0} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{0, 0} (fun o => (P o).flow) A} {J : Set ℝ} {H : NNReal}
  {hI : ∀ o, (P o).times.OrdConnected} {hIn : ∀ o, (P o).times.Nontrivial}
  {hcompat : RegularPartsCompatible P} {xInf : (P none).flow.SpaceTime}

/-- **The realization from a witness has a countable dense set of good times**: the conclusion of
`Witness.exists_realization_of_chartFlows_window` (a realization whose charts have dimension `n`)
feeds `Realization.exists_countable_dense_isGoodTime` (the set `Q` of the proof of Lemma 9.23,
l.5627). -/
theorem exists_realization_countable_dense_isGoodTime (hS : Setting P C J H)
    (w : Witness C J hI hIn hcompat xInf) (hlt : ∃ s ∈ I none, (xInf.time : ℝ) < s) {n : ℕ}
    (hwin : ∃ (r α : ℝ), 0 < r ∧ 0 < α ∧ ∃ φ₀ : ℕ → ℕ, StrictMono φ₀ ∧ ∀ k,
      ∃ (ψ : (P (some (φ₀ k))).flow.RegularChart) (hn : ψ.dim = n) (yk : ψ.Carrier)
        (ht : ((w.point (φ₀ k)).time : ℝ) ∈ ψ.times),
        ψ.toSpaceTime (yk, ⟨_, ht⟩) = w.point (φ₀ k) ∧
          ((ψ.toChartFlow yk (w.point (φ₀ k)).time).castDim hn).Bounds r α ∧
          Icc (((w.point (φ₀ k)).time : ℝ) - r ^ 2) ((w.point (φ₀ k)).time + r ^ 2) ⊆
            ψ.openTimes) :
    ∃ (r : ℝ) (hr : 0 < r) (c : ℕ → ChartFlow.{0} n) (τ : ℕ → ℝ)
      (L : ChartFlowLimit c hr (terminalRadius n r / 8) (3 * terminalRadius n r / 2))
      (D : Realization P C J H L τ xInf w.point), (∀ k, (D.chart k).dim = n) ∧ 0 < D.ρ₀ ∧
        ∃ Q : Set ℝ, Q.Countable ∧ (∀ x ∈ Q, D.IsGoodTime x) ∧ Ioo D.lo D.hi ⊆ closure Q := by
  obtain ⟨r, hr, c, τ, L, D, hD⟩ := w.exists_realization_of_chartFlows_window hS hlt hwin
  exact ⟨r, hr, c, τ, L, D, hD, D.ρ₀_pos, D.exists_countable_dense_isGoodTime⟩

end Witness

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.ConstructExamples

end
