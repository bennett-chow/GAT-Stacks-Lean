/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartHeatLimit
import RicciFlow.Bamler.MetricFlow.Lemma923MapExtension
import RicciFlow.Bamler.MetricFlow.Lemma923MapSliceExamples

/-!
# The heat-lift core of Claim 9.23.8(b) in dimension `0`

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23: Claim 9.23.4(b), (d) (`Cl_chi_infty_basic_prop`, arXiv v2
`synthflow31-arxiv-2.tex`, l.5631–5649, proof l.5653–5682) and Claim 9.23.8(b) (`Cl_chi_chart`,
l.5915–5920, proof l.5923). Review R-AIR12 A3: the `D`-generic core of lane L6b
(`LimitMap.exists_heat_limit_eq`, `KernelExtension.exists_heat_eq_on_Q`,
`KernelExtension.heatField_of_lift`) had no concrete instance in any dimension. Here it is
instantiated on the `0`-dimensional realization `pointRealization` of
`Lemma923MapRealizationExamples` (the constant one-point sequence over `ℝ`, the static point
`pointLimit` of `ℝ⁰` on the window `[-3, 1]`, the realization window `(-1/2, 1/2)`, `τ = 0` and
`t(x_∞) = 0`), with an explicit lift provider in place of the chart provider
`IsChartRealization.heatLiftProvider` (which does not apply: `pointLimit` is not a
`ChartFlowLimit`).

* The kernels of the one-point flow are Dirac masses, so the heat flow from `t*` of a datum `G`
  on `Z_{t*}` is `G(pt)` at the times `≥ t*` and `0` before (`spaceTimeHeat_pointCorrespondence`).
* The lift `pointHeatLift t* (G pt)` is `G(pt)` at the times `σ ≥ t*` and `0` before, on every
  flow of `pointLimit`. Since `τ = 0`, the shifted window time `w - τ_k` is `w`, so the lift
  identity of `Realization.IsHeatLift` holds at every index and every window time, before `t*`
  included. The lift does not depend on the index, so the pair indexing of the identity
  (`spaceTimeHeat` at the pair `some (D.idx k)`, the lift at the flow `L.sub k`) is immediate.
* On the slab `(t₀, 1)` with `t₀ > t* - t(x_∞) = t*` the lift is the constant `G(pt)`: smooth,
  bounded by `‖G‖`, and a solution of the heat equation (the Laplacian of a constant vanishes).
* IC-45's `hS`, `hslab`, `hreg` for `pointLimit` hold on `[-3, 1]`: the constant metric of `ℝ⁰`
  is a Ricci flow (`isRicciFlowOn_const_of_fin_zero`).

The field `HeatField` for `pointRealization` was already proved directly
(`pointRealization_heatField`, `Lemma923ChartAssemblyExamples`); the point here is the route
through the `D`-generic core.

## Main results

* `spaceTimeHeat_pointCorrespondence`: the heat flow from `t*` on the one-point sequence.
* `pointRealization_heatLiftProvider`: `Realization.HeatLiftProvider` for `pointRealization`.
* `pointSlab_isSolutionOn`, `pointLimit_slab_subset_carrier`, `pointLimit_slab_subset_regular`:
  IC-45's `hS`, `hslab`, `hreg` for `pointLimit` on `pointSlab = [-3, 1]`.
* `pointRealization_exists_heat_limit_eq`: Claim 9.23.4(b) on `Q` for `pointRealization`
  (`LimitMap.exists_heat_limit_eq` with the lift), with the limit identified as `G(pt)`.
* `pointRealization_heatField_of_lift`: Claim 9.23.8(b), `KernelExtension.HeatField` for every
  kernel extension of every limit map of `pointRealization`, through
  `KernelExtension.heatField_of_lift` (hence through `KernelExtension.exists_heat_eq_on_Q` and
  `LimitMap.exists_heat_limit_eq`).
* `pointRealization_exists_heatField_of_lift`: a limit map with a kernel extension exists, so the
  previous statement is not vacuous.

## Labels

Everything here is **P** (examples and non-vacuity). In dimension `0` every distance and every
curvature vanishes, so these examples show that the hypotheses of the core are jointly
satisfiable and that its conclusions can be used; they do not exercise the chart geometry or the
chart provider.
-/

open Set Filter MeasureTheory Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff NNReal BoundedContinuousFunction

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

open MetricFlowPair MetricFlow.Correspondence

/-- `ℝ⁰`, the model of the `0`-dimensional example. -/
local notation "ℝ⁰" => EuclideanSpace ℝ (Fin 0)

/-! ### The heat flows from `t*` and their lifts -/

/-- **The heat flow from `t*` of a datum on the one-point sequence** (`spaceTimeHeat` for
`pointCorrespondence`): the kernels of the one-point flow are Dirac masses, so at a space-time
point at or after `t*` the value is the datum's value at the point, and before `t*` it is `0`. -/
theorem spaceTimeHeat_pointCorrespondence {tStar : ℝ} (hA : tStar ∈ pointPair.times)
    (G : pointCorrespondence.Space ⟨tStar, hA⟩ →ᵇ ℝ) (o : Option ℕ)
    (z : pointPair.flow.SpaceTime) :
    spaceTimeHeat pointCorrespondence hA G o z =
      if tStar ≤ (z.time : ℝ) then G PUnit.unit else 0 := by
  by_cases h : tStar ≤ (z.time : ℝ)
  · rw [spaceTimeHeat_of_mem hA G (mem_univ tStar) z h, ite_eq_left h]
    exact integral_dirac _ _
  · rw [ite_eq_right h]
    unfold spaceTimeHeat
    exact dite_eq_right fun h' => h h'.2

/-- **The heat-flow lift on the static point** of a value `a` from the time `t*`: `a` at the
times `σ ≥ t*` and `0` before, on every flow of `pointLimit`. -/
def pointHeatLift (tStar a : ℝ) : ℕ → ℝ → ℝ⁰ → ℝ :=
  fun _ σ _ => if tStar ≤ σ then a else 0

/-- **`pointRealization` provides heat-flow lifts** (`Realization.HeatLiftProvider`, the
hypothesis of `KernelExtension.heatField_of_lift`): for `t*` in the window, a datum `G` on
`Z_{t*}` and a slab start `t₀ > t* - t(x_∞) = t*`, the lift `pointHeatLift t* (G pt)` is the
constant `G(pt)` on `(t₀, 1) × ℝ⁰` (smooth, a solution of the heat equation, bounded by `‖G‖`), and
at every index and every window time it is the heat flow from `t*` of `G` on the one-point flow
(`spaceTimeHeat_pointCorrespondence`, with `τ = 0`). -/
theorem pointRealization_heatLiftProvider : pointRealization.HeatLiftProvider := by
  intro tStar _ hA G t₀ ht₀
  have htt₀ : tStar < t₀ := (sub_zero tStar).symm.trans_lt ht₀
  refine ⟨pointHeatLift tStar (G PUnit.unit), fun _ => ?_, fun _ σ hσ x => ?_,
    fun _ σ hσ _ => ?_, Eventually.of_forall fun k w hw p => ?_⟩
  · exact contMDiffOn_const.congr fun z hz => ite_eq_left (htt₀.trans hz.1.1).le
  · have hσ' : tStar < σ := htt₀.trans hσ.1
    change HasDerivAt (fun σ' => if tStar ≤ σ' then G PUnit.unit else 0)
      (laplacian (LeviCivita euclideanMetric) euclideanMetric
        (fun _ : ℝ⁰ => if tStar ≤ σ then G PUnit.unit else 0) x) σ
    rw [laplacian_const]
    refine (hasDerivAt_const σ (G PUnit.unit)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hσ'] with σ' h
    exact ite_eq_left h.le
  · change |if tStar ≤ σ then G PUnit.unit else 0| ≤ ‖G‖
    rw [ite_eq_left (htt₀.trans hσ.1).le, ← Real.norm_eq_abs]
    exact G.norm_coe_le_norm _
  · rw [spaceTimeHeat_pointCorrespondence]
    change (if tStar ≤ w - 0 then G PUnit.unit else 0) = if tStar ≤ w then G PUnit.unit else 0
    rw [sub_zero]

/-! ### IC-45's inputs for `pointLimit` -/

/-- The time interval `[-3, 1]` of `pointLimit`, closed, with regular times `(-3, 1)`. -/
abbrev pointSlab : RealTimeInterval :=
  RealTimeInterval.closed (-3) 1 (by norm_num)

/-- **IC-45's `hS` for `pointLimit`**: the flows of `pointLimit` (the constant Euclidean metric of
`ℝ⁰`) are solutions over `pointSlab`. -/
theorem pointSlab_isSolutionOn :
    IsSolutionOn (toSolutionOn (fun _ : ℝ => (euclideanMetric : SmoothRiemannianMetric (𝓡 0) ℝ⁰))
      pointSlab) :=
  (isRicciFlowOn_const_of_fin_zero _).isSolutionOn_closed (by norm_num) (subset_univ _)

/-- **IC-45's `hslab` for `pointLimit`**: the convergence window `[(s + t)/2, t] = [-1, 1]` lies in
`pointSlab`. -/
theorem pointLimit_slab_subset_carrier : Icc ((-3 + 1) / 2 : ℝ) 1 ⊆ pointSlab.carrier :=
  fun _ hσ => ⟨by linarith [hσ.1], hσ.2⟩

/-- **IC-45's `hreg` for `pointLimit`**: `(-1, 1)` lies in the regular times of `pointSlab`. -/
theorem pointLimit_slab_subset_regular : Ioo ((-3 + 1) / 2 : ℝ) 1 ⊆ pointSlab.regular :=
  fun _ hσ => ⟨by linarith [hσ.1], hσ.2⟩

/-! ### The core on `pointRealization` -/

/-- **Claim 9.23.4(b) on `Q` for `pointRealization`** (`LimitMap.exists_heat_limit_eq` with the
lift `pointHeatLift`): for `t* ∈ Q`, a datum `G` on `Z_{t*}` and a slab start `t₀ ∈ [-1, 1)` with
`t* < t₀`, the smooth limit `V` solves the heat equation of the limit flow on `(t₀, 1) × ℝ⁰`, and
at the times `w ∈ Q ∩ (t₀, 1)` it is the datum's value `G(pt)`. -/
theorem pointRealization_exists_heat_limit_eq (Φ : LimitMap pointRealization) {tStar : ℝ}
    (htQ : tStar ∈ Φ.Q) (hA : tStar ∈ pointPair.times)
    (G : pointCorrespondence.Space ⟨tStar, hA⟩ →ᵇ ℝ) {t₀ : ℝ} (ht₀ : -1 ≤ t₀) (ht₀t : t₀ < 1)
    (htt₀ : tStar < t₀) :
    ∃ V : ℝ × pointLimit.Q → ℝ,
      ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 0)) 𝓘(ℝ, ℝ) ∞ V
        (Ioo t₀ 1 ×ˢ (pointLimit.domain : Set pointLimit.Q)) ∧
      (∀ σ ∈ Ioo t₀ 1, ∀ x : pointLimit.domain, HasDerivAt (fun σ' => V (σ', x.val))
        (laplacian (LeviCivita (pointLimit.limit σ)) (pointLimit.limit σ)
          (fun z : pointLimit.domain => V (σ, z.val)) x) σ) ∧
      ∀ w ∈ Φ.Q, w ∈ Ioo t₀ 1 → ∀ p : pointRealization.space,
        V (w, (p : pointLimit.domain).val) = G PUnit.unit := by
  obtain ⟨ul, hul, hulP, hulB, hlift⟩ := pointRealization_heatLiftProvider tStar
    (Φ.good tStar htQ).1 hA G t₀ ((sub_zero tStar).trans_lt htt₀)
  have hG : LipschitzWith 0 G := LipschitzWith.of_dist_le_mul fun x y => by
    rw [show x = y from rfl, dist_self, dist_self, mul_zero]
  obtain ⟨V, hVs, hVpde, hVeq⟩ := Φ.exists_heat_limit_eq (fun _ => pointSlab_isSolutionOn)
    pointLimit_slab_subset_carrier pointLimit_slab_subset_regular htQ hA G hG
    (by linarith) ht₀t ul hul hulP hulB hlift
  refine ⟨V, hVs, hVpde, fun w hw hwT p => ?_⟩
  have h := hVeq w hw (htt₀.trans hwT.1) ((sub_zero w).symm ▸ hwT) p
  rw [spaceTimeHeat_pointCorrespondence, ite_eq_left (htt₀.trans hwT.1).le] at h
  exact (congrArg (fun σ => V (σ, (p : pointLimit.domain).val)) (sub_zero w).symm).trans h

variable {Φ : LimitMap pointRealization} {Cs : ℝ}

/-- **Claim 9.23.8(b) for `pointRealization` through the `D`-generic core** (R-AIR12 A3): every
kernel extension of every limit map of `pointRealization` satisfies `KernelExtension.HeatField`,
by `KernelExtension.heatField_of_lift` with IC-45's inputs for `pointLimit` and the provider
`pointRealization_heatLiftProvider` (the direct proof is `pointRealization_heatField`). -/
theorem pointRealization_heatField_of_lift (X : KernelExtension Φ Cs) : X.HeatField :=
  X.heatField_of_lift (fun _ => pointSlab_isSolutionOn) pointLimit_slab_subset_carrier
    pointLimit_slab_subset_regular pointRealization_heatLiftProvider

/-- **The previous statement is not vacuous**: `pointRealization` has a limit map with a kernel
extension (Claims 9.23.3 and 9.23.5(a)), and it satisfies `HeatField` through the `D`-generic
core. -/
theorem pointRealization_exists_heatField_of_lift :
    ∃ (Φ : LimitMap pointRealization) (Cs : ℝ) (X : KernelExtension Φ Cs), X.HeatField := by
  obtain ⟨Φ, -⟩ := pointRealization_exists_limitMap
  obtain ⟨Cs, -, ⟨X⟩⟩ := Φ.exists_kernelExtension
  exact ⟨Φ, Cs, X, pointRealization_heatField_of_lift X⟩

end Bamler.MetricFlow.SmoothConvergence.Lemma923Map.Examples

end
