/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceZeroDim
import RicciFlow.Bamler.MetricFlow.Lemma923MapRealizationExamples

/-!
# Lemma 9.23 in dimension `0`: examples

Non-vacuity of `SmoothConvergenceZeroDim` and `LocalFlowLimitZeroDim` (Bamler, *Compactness
theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4, Lemma 9.23 for `n = 0`),
with the conclusions used.

- **A disconnected family (L4c-1a, L4c-1b).** `discreteMetric` is the Riemannian metric of a
  discrete space modelled on `ℝ⁰`. The pointed family `(Fin (i + 2), discreteMetric, last point)`
  of finite sets with `i + 2` points has a local flow limit for every window and all radii
  (`nonempty_localFlowLimit_of_fin_zero`); the capture property of the static limit
  `LocalFlowLimit.staticPoint` shows that closed balls of every radius are points, because the
  connected components are points (`subsingleton_connectedComponentOpen_of_fin_zero`).
- **Chart flows (L4c-1c).** `pointFlow`, the point `ℝ⁰` as a chart flow of dimension `0`, has the
  bounds of Definition 9.20 (`pointFlow_bounds`), and the constant sequence of `pointFlow` has a
  local limit for all radii (`exists_localFlowLimit_of_chartFlows_zero`) and for the radii of
  `exists_localFlowLimit_of_chartFlows` (`exists_localFlowLimit_of_chartFlows_all` at `n = 0`).
- **Constant point masses.** On the `0`-dimensional regular chart `onePointChart` of the one-point
  flow over `ℝ`, `RegularChart.measure_slice_singleton_eq_of_dim_eq_zero` holds on `J = ℝ` for the
  Dirac flow, and on the window of the realization `pointRealization` of
  `Lemma923MapRealizationExamples` along its charts, in the form needed for the mass input of
  Lemma 9.23 in dimension `0`: `μ_w({x_k(w)}) = μ_{w₀}({x_k(w₀)})` for all window times `w, w₀`.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence.ZeroDimExamples

/-- `ℝ⁰`, the model of the `0`-dimensional examples. -/
local notation "ℝ⁰" => EuclideanSpace ℝ (Fin 0)

/-- `ℝ⁰` is a point. -/
theorem subsingleton_zero : Subsingleton ℝ⁰ :=
  subsingleton_euclideanSpace_of_eq_zero rfl

attribute [local instance] subsingleton_zero

/-! ### A disconnected `0`-dimensional family -/

section Discrete

/-- `ℝ⁰` has exactly one point. -/
@[instance_reducible] def uniqueZero : Unique ℝ⁰ :=
  uniqueOfSubsingleton 0

attribute [local instance] uniqueZero ChartedSpace.ofDiscreteTopology

/-- A discrete space is a smooth manifold modelled on `ℝ⁰` (with the charts
`ChartedSpace.ofDiscreteTopology`). -/
theorem isManifold_discrete (X : Type) [TopologicalSpace X] [DiscreteTopology X] :
    IsManifold 𝓘(ℝ, ℝ⁰) ∞ X :=
  IsManifold.of_discreteTopology _

attribute [local instance] isManifold_discrete

/-- **The Riemannian metric of a discrete space modelled on `ℝ⁰`**: the tangent spaces are zero,
so the inner products vanish, and smoothness is automatic on a discrete space. -/
def discreteMetric (X : Type) [TopologicalSpace X] [DiscreteTopology X] :
    SmoothRiemannianMetric 𝓘(ℝ, ℝ⁰) X where
  inner _ := 0
  symm _ _ _ := rfl
  pos _ _ hv := (hv (Subsingleton.elim (α := ℝ⁰) _ _)).elim
  isVonNBounded b := by
    have : Subsingleton (TangentSpace 𝓘(ℝ, ℝ⁰) b) := inferInstanceAs (Subsingleton ℝ⁰)
    exact Bornology.IsVonNBounded.of_subsingleton
  contMDiff := contMDiff_of_discreteTopology

/-- **L4c-1b on a disconnected family**: the pointed family of finite sets with `i + 2` points,
the metric constant in time and the last point as base point, has a local flow limit for the
window `[0, 1]` and every capture radius `r` and ball radius `R`. -/
example (r R : ℝ) :
    Nonempty (LocalFlowLimit (M := fun i => Fin (i + 2)) (fun i _ => discreteMetric (Fin (i + 2)))
      (fun i => Fin.last (i + 1)) (show (0 : ℝ) < 1 by norm_num) r R) :=
  nonempty_localFlowLimit_of_fin_zero _ _ _ _ _

/-- **The capture property of the static limit, used** (L4c-1a): in the finite set with `k + 2`
points the closed ball of every radius `r` about the last point is that point, since its image
under the charts of `LocalFlowLimit.staticPoint` is the connected component of the base point. -/
example (r R : ℝ) (k : ℕ) :
    riemannianClosedBallOf (discreteMetric (Fin (k + 2))) (Fin.last (k + 1)) r ⊆
      {Fin.last (k + 1)} := by
  intro z hz
  obtain ⟨_, ⟨q, -, rfl⟩, rfl⟩ := (LocalFlowLimit.staticPoint (M := fun i => Fin (i + 2))
    (fun i _ => discreteMetric (Fin (i + 2))) (fun i => Fin.last (i + 1))
    (show (0 : ℝ) < 1 by norm_num) r R).closedBall_subset k hz
  exact rfl

/-- **L4c-1a on a disconnected manifold**: the connected component of a point of `Fin (k + 2)`
(with the charts `ChartedSpace.ofDiscreteTopology`) is a point. -/
example (k : ℕ) (x : Fin (k + 2)) :
    Subsingleton (connectedComponentOpen (I := 𝓘(ℝ, ℝ⁰)) x) :=
  subsingleton_connectedComponentOpen_of_fin_zero x

end Discrete

/-! ### Chart flows of dimension `0` -/

/-- The point `ℝ⁰` as a chart flow of dimension `0`, based at `0` at time `0`. -/
abbrev pointFlow : ChartFlow.{0} 0 where
  Carrier := ℝ⁰
  metric := fun _ => euclideanMetric
  point := 0
  time := 0

/-- The Riemannian volume of the point `ℝ⁰` is positive and finite. -/
theorem volume_zero_pos :
    0 < ((riemannianVolumeMeasure (𝓡 0) ℝ⁰ euclideanMetric) univ).toReal := by
  have := riemannianVolumeMeasure_isOpenPosMeasure (I := 𝓡 0) (M := ℝ⁰) euclideanMetric
  have := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓡 0) (M := ℝ⁰) euclideanMetric
  exact ENNReal.toReal_pos (isOpen_univ.measure_ne_zero _ univ_nonempty)
    isCompact_univ.measure_lt_top.ne

/-- **The chart bounds of Definition 9.20 hold in dimension `0`**: `pointFlow` is a Ricci flow,
its balls are relatively compact, its curvature vanishes, and the ball of radius `1/2` is all of
`ℝ⁰`, of volume `vol(ℝ⁰)`. -/
theorem pointFlow_bounds :
    pointFlow.Bounds 1 ((riemannianVolumeMeasure (𝓡 0) ℝ⁰ euclideanMetric) univ).toReal where
  isRicciFlowOn := (isRicciFlowOn_const_of_subsingleton _).mono (subset_univ _)
  isCompact_closure := Set.subsingleton_of_subsingleton.isCompact
  curvature _ _ z _ := (curvDerivNorm_eq_zero_of_finrank_le_one _
    (by rw [finrank_euclideanSpace_fin]; exact zero_le_one) 0 z).le.trans (by norm_num)
  volume := by
    have := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (I := 𝓡 0) (M := ℝ⁰)
      euclideanMetric
    have hball : riemannianBallOf (pointFlow.metric pointFlow.time) pointFlow.point (1 / 2) =
        univ := eq_univ_of_forall fun z => by
      change riemannianEDistOf _ (0 : ℝ⁰) z < _
      rw [Subsingleton.elim z 0, riemannianEDistOf_self]
      exact ENNReal.ofReal_pos.2 (by norm_num)
    rw [hball, ENNReal.ofReal_toReal isCompact_univ.measure_lt_top.ne]

/-- **L4c-1c on a constant sequence**: the constant sequence of `pointFlow`, restricted to its base
balls of radius `1` and shifted in time, has a local flow limit on `[-1/3, 1/3]` for every capture
radius `r₁` and ball radius `R₁`, with no bounds. -/
example (r₁ R₁ : ℝ) :
    Nonempty (LocalFlowLimit
      (M := fun _ : ℕ => baseBall pointFlow.metric pointFlow.time pointFlow.point 1)
      (fun _ => (ballSolution pointFlow.metric pointFlow.time pointFlow.point 1 (1 ^ 2)
        (pow_pos one_pos 2)).base.metric)
      (fun _ => baseBallCenter pointFlow.metric pointFlow.time pointFlow.point one_pos)
      (neg_lt_div_three (pow_pos one_pos 2)) r₁ R₁) :=
  exists_localFlowLimit_of_chartFlows_zero (fun _ => pointFlow) one_pos r₁ R₁

/-- **The chart-flow local limit theorem in dimension `0`, with the radii of the general case**
(`exists_localFlowLimit_of_chartFlows_all` at `n = 0`, its hypotheses discharged by
`pointFlow_bounds`). -/
example :
    Nonempty (LocalFlowLimit
      (M := fun _ : ℕ => baseBall pointFlow.metric pointFlow.time pointFlow.point 1)
      (fun _ => (ballSolution pointFlow.metric pointFlow.time pointFlow.point 1 (1 ^ 2)
        (pow_pos one_pos 2)).base.metric)
      (fun _ => baseBallCenter pointFlow.metric pointFlow.time pointFlow.point one_pos)
      (neg_lt_div_three (pow_pos one_pos 2)) (terminalRadius 0 1 / 8)
      (3 * terminalRadius 0 1 / 2)) :=
  exists_localFlowLimit_of_chartFlows_all (fun _ => pointFlow) one_pos volume_zero_pos
    fun _ => pointFlow_bounds

/-! ### Constant point masses -/

/-- The Dirac conjugate heat flow of the one-point flow over `ℝ`. -/
abbrev pointConjugate : (onePoint (univ : Set ℝ)).ConjugateHeatFlow :=
  MetricFlowPair.FullExtensionExample.onePointConjugate univ

/-- **Constant point masses on `onePointChart`**: for the Dirac conjugate heat flow of the
one-point flow over `ℝ`, `J = ℝ` and every chart point `q`, `μ_s({φ_s(q)}) = μ_t({φ_t(q)})`. -/
example (q : onePointChart.Carrier) (s t : ℝ) :
    (pointConjugate.probability ⟨s, trivial⟩ : Measure _) {onePointChart.slice ⟨s, trivial⟩ q} =
      (pointConjugate.probability ⟨t, trivial⟩ : Measure _) {onePointChart.slice ⟨t, trivial⟩ q} :=
  onePointChart.measure_slice_singleton_eq_of_dim_eq_zero rfl (J := univ) subset_rfl
    ordConnected_univ (fun s _ => ⟨s + 1, trivial, by linarith⟩) _ q trivial trivial

open Lemma923Map.Examples in
/-- **Constant point masses along a realization of Lemma 9.23 in dimension `0`**: along the charts
of `pointRealization`, for all times `w, w₀` of its window and every point `p` of the limit domain,
the conjugate heat measures of the chart points `x_k(w) = φ_k(p, w)` agree:
`μ_w({x_k(w)}) = μ_{w₀}({x_k(w₀)})`. The proof only uses that the charts have dimension `0` and
that the window `(lo, hi)` is a right-open interval of chart times. -/
example (k : ℕ) {w w₀ : ℝ} (hw : w ∈ Ioo pointRealization.lo pointRealization.hi)
    (hw₀ : w₀ ∈ Ioo pointRealization.lo pointRealization.hi) (p : pointLimit.domain) :
    (pointPair.conjugate.probability ⟨w, pointRealization.times_some k hw⟩ : Measure _)
        {pointRealization.slice k hw p} =
      (pointPair.conjugate.probability ⟨w₀, pointRealization.times_some k hw₀⟩ : Measure _)
        {pointRealization.slice k hw₀ p} :=
  (pointRealization.chart k).measure_slice_singleton_eq_of_dim_eq_zero rfl
    (fun _ hv => (pointRealization.window_openTimes k (Ioo_subset_Icc_self hv)).1)
    ordConnected_Ioo
    (fun _ hv => (exists_between hv.2).imp fun _ h => ⟨⟨hv.1.trans h.1, h.2⟩, h.1⟩)
    pointPair.conjugate (pointRealization.toCarrier k p) hw hw₀

end Bamler.MetricFlow.SmoothConvergence.ZeroDimExamples

end
