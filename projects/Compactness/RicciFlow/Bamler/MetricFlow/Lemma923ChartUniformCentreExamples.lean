/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.Lemma923ChartUniformCentre
import RicciFlow.Bamler.MetricFlow.Lemma923ChartUniformRealizationExamples
import RicciFlow.Bamler.MetricFlow.Lemma923MapSliceExamples
import RicciFlow.Bamler.MetricFlow.SmoothConvergenceZeroDimMassPos

/-!
# Non-vacuity of UC7, the uniform parabolic ball about `x_∞`

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Section 9.4,
proof of Lemma 9.23, Claims 9.23.5(b) and 9.23.7. UC7 of the L7-W plan
(the project notes §3, `Lemma923ChartUniformCentre`) is applied, with every hypothesis
discharged and its conclusion used:

- `pointRealization_uniformShape`: the `0`-dimensional realization `pointRealization` of
  `Lemma923MapRealizationExamples` (window `(-1/2, 1/2)`, room `1`) has the uniform shape
  `(1/2, 1, 4)`.
- `pointRealization_parabolicBall_subset_range`: one parabolic ball `P^*(x_∞; ρ)`,
  `ρ = centreRadius 0 (1/2) 1 4 > 0`, is a neighbourhood of `x_∞` and lies in the image of `φ_∞`
  for **every** limit map of `pointRealization` and **every** kernel extension of it, and these
  exist.
- `pointRealization_parabolicBall_subset_image_of_uniformShape`: the located form (UC-F′) for the
  same `ρ`: every point of `P^*(x_∞; ρ)` is `φ_∞(q, t)` with
  `d_{g'_t}(c, q) ≤ centreSpreadConst 0 4 * ρ` and `|t - t(x_∞)| ≤ ρ²`, for every limit map and
  every kernel extension.
- `pointPair_chartRealization_parabolicBall_subset_range`: the same for the chart realization of
  UC1 and UC6 (`exists_chartRealization_of_chartFlows_uniformShape`) of the constant one-point
  sequence with the identity charts: its exports form `UniformShape` with
  `δu = windowMargin = 1/12`, `ρu = uniformLimitBallRadius 0 1` and
  `A' = 4 (1/3)/uniformRoomRadius 0 1²`; the radius `ρ` is chosen from these constants before the
  realization; limit maps exist (`Realization.massPos_of_dim_eq_zero`).

In dimension `0` all distances vanish, so these examples show that the hypotheses are jointly
satisfiable and that the radius is chosen before the realization; they do not exercise the chart
geometry.

Labels: as in `Lemma923ChartUniformCentre` (UC7 is **C given `UniformShape`**, on the inherited
grounds of Claim 9.23.5, on `MassPos` through `Φ`). No K.
-/

open Set Filter Topology
open DifferentialGeometry DifferentialGeometry.Geometry
open RicciFlow.Geometry RicciFlow.Geometry.LocalFlowLimitAdapter
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace Bamler.MetricFlow.SmoothConvergence.UniformCentreExamples

open Lemma923Map Lemma923Map.Examples SmoothConvergence.Examples SmoothConvergence.ZeroDimExamples
open ChartFlow

/-- **`pointRealization` has the uniform shape `(1/2, 1, 4)`**: its window `(-1/2, 1/2)` contains
`[0 - 1/2, 0 + 1/2]`, `4 (hi - lo)/ρ₀² = 4`, `ρ₀ = 1`, and the limit domain is a point, so every
closed ball is compact and lies in `M' = univ`. -/
theorem pointRealization_uniformShape : pointRealization.UniformShape (1 / 2) 1 4 where
  lo_le := show (-1 / 2 : ℝ) ≤ 0 - 1 / 2 by norm_num
  le_hi := show (0 : ℝ) + 1 / 2 ≤ 1 / 2 by norm_num
  ratio_le := show 4 * (1 / 2 - (-1 / 2)) / (1 : ℝ) ^ 2 ≤ 4 by norm_num
  radius_le := show (1 : ℝ) ≤ 1 from le_rfl
  closedBall _ _ := ⟨Set.subsingleton_of_subsingleton.isCompact, subset_univ _⟩

/-- **UC7 for `pointRealization`**: the parabolic ball `P^*(x_∞; ρ)` with
`ρ = centreRadius 0 (1/2) 1 4 > 0` is a neighbourhood of `x_∞` in the natural topology, kernel
extensions of limit maps of `pointRealization` exist, and the ball lies in the image of `φ_∞` for
every limit map and every kernel extension (with any constant). -/
theorem pointRealization_parabolicBall_subset_range :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ∃ hb : (basePoint.time : ℝ) - ((ρ ^ 2 : ℝ≥0) : ℝ) ∈ pointPair.times,
      pointPair.flow.parabolicBall basePoint ρ hb ∈ 𝓝 basePoint ∧
      (∃ (Φ : LimitMap pointRealization) (Cs : ℝ), Nonempty (KernelExtension Φ Cs)) ∧
      ∀ (Φ : LimitMap pointRealization) (Cs : ℝ) (X : KernelExtension Φ Cs),
        pointPair.flow.parabolicBall basePoint ρ hb ⊆ range X.toSpaceTime := by
  have hc := centreRadius_pos.{0} (H := 0) (A' := 4) (show (0 : ℝ) < 1 / 2 by norm_num) one_pos
  have hρ : 0 < Real.toNNReal (centreRadius.{0} 0 (1 / 2) 1 4) := Real.toNNReal_pos.2 hc
  have hb : (basePoint.time : ℝ) -
      (((Real.toNNReal (centreRadius.{0} 0 (1 / 2) 1 4)) ^ 2 : ℝ≥0) : ℝ) ∈ pointPair.times :=
    pointPair_setting.fullyDefined none (mem_univ _)
  obtain ⟨Φ, -⟩ := pointRealization_exists_limitMap
  obtain ⟨Cs, -, hX⟩ := Φ.exists_kernelExtension
  exact ⟨_, hρ, hb, pointPair.flow.parabolicBall_mem_nhds basePoint _ hρ hb, ⟨Φ, Cs, hX⟩,
    fun Φ Cs X => X.parabolicBall_subset_range_of_uniformShape pointRealization_uniformShape hρ
      (Real.coe_toNNReal _ hc.le).le hb⟩

/-- **UC7, located (UC-F′), for `pointRealization`**: with `ρ = centreRadius 0 (1/2) 1 4 > 0`, the
parabolic ball `P^*(x_∞; ρ)` is a neighbourhood of `x_∞`, kernel extensions of limit maps of
`pointRealization` exist, and for every limit map and every kernel extension (with any constant)
every point of the ball is `φ_∞(q, t)` with `d_{g'_t}(c, q) ≤ centreSpreadConst 0 4 * ρ` and
`|t - t(x_∞)| ≤ ρ²`. -/
theorem pointRealization_parabolicBall_subset_image_of_uniformShape :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ∃ hb : (basePoint.time : ℝ) - ((ρ ^ 2 : ℝ≥0) : ℝ) ∈ pointPair.times,
      pointPair.flow.parabolicBall basePoint ρ hb ∈ 𝓝 basePoint ∧
      (∃ (Φ : LimitMap pointRealization) (Cs : ℝ), Nonempty (KernelExtension Φ Cs)) ∧
      ∀ (Φ : LimitMap pointRealization) (Cs : ℝ) (X : KernelExtension Φ Cs),
        pointPair.flow.parabolicBall basePoint ρ hb ⊆ X.toSpaceTime ''
          {q : pointRealization.space × Ioo pointRealization.lo pointRealization.hi |
            riemannianEDistOf (pointRealization.limitMetric (q.2 : ℝ))
                ⟨pointLimit.center, pointLimit.center_mem⟩ (q.1 : pointLimit.domain) ≤
              ENNReal.ofReal (centreSpreadConst.{0} 0 4 * ρ) ∧
            |(q.2 : ℝ) - basePoint.time| ≤ (ρ : ℝ) ^ 2} := by
  have hc := centreRadius_pos.{0} (H := 0) (A' := 4) (show (0 : ℝ) < 1 / 2 by norm_num) one_pos
  have hρ : 0 < Real.toNNReal (centreRadius.{0} 0 (1 / 2) 1 4) := Real.toNNReal_pos.2 hc
  have hb : (basePoint.time : ℝ) -
      (((Real.toNNReal (centreRadius.{0} 0 (1 / 2) 1 4)) ^ 2 : ℝ≥0) : ℝ) ∈ pointPair.times :=
    pointPair_setting.fullyDefined none (mem_univ _)
  obtain ⟨Φ, -⟩ := pointRealization_exists_limitMap
  obtain ⟨Cs, -, hX⟩ := Φ.exists_kernelExtension
  exact ⟨_, hρ, hb, pointPair.flow.parabolicBall_mem_nhds basePoint _ hρ hb, ⟨Φ, Cs, hX⟩,
    fun Φ Cs X => X.parabolicBall_subset_image_of_uniformShape pointRealization_uniformShape hρ
      (Real.coe_toNNReal _ hc.le).le hb⟩

/-- **UC7 for the chart realization of UC1 and UC6 in dimension `0`.** The radius
`ρ = centreRadius 0 (1/12) ρu A'`, `ρu = uniformLimitBallRadius 0 1`,
`A' = 4 (1/3)/uniformRoomRadius 0 1²`, is fixed before the realization, and `P^*(x_∞; ρ)` is a
neighbourhood of `x_∞`. The chart realization `D` of
`exists_chartRealization_of_chartFlows_uniformShape` for the constant one-point sequence with the
identity charts `onePointChart` has the uniform shape
`(1/12, ρu, A')` (its exports, with `windowMargin (-1) 0 1 (1/3) = 1/12`), kernel extensions of
limit maps of `D` exist (`Realization.massPos_of_dim_eq_zero`), and the ball lies in the image of
`φ_∞` for every limit map of `D` and every kernel extension. -/
theorem pointPair_chartRealization_parabolicBall_subset_range :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ∃ hb : (basePoint.time : ℝ) - ((ρ ^ 2 : ℝ≥0) : ℝ) ∈ pointPair.times,
      pointPair.flow.parabolicBall basePoint ρ hb ∈ 𝓝 basePoint ∧
      ∃ (L : ChartFlowLimit (fun _ : ℕ => (onePointChart.toChartFlow
            (0 : EuclideanSpace ℝ (Fin 0)) (basePoint.time : ℝ)).castDim
              (rfl : onePointChart.dim = 0))
          one_pos (terminalRadius 0 1 / 8) (4 * (Real.sqrt (distortion 0) * 1)))
        (D : Realization (fun _ : Option ℕ => pointPair) pointCorrespondence univ 0 L
          (fun _ => (basePoint.time : ℝ)) basePoint (fun _ => basePoint)),
        D.UniformShape (1 / 12) (uniformLimitBallRadius 0 1)
          (4 * (1 ^ 2 / 3) / uniformRoomRadius 0 1 ^ 2) ∧
        (∃ (Φ : LimitMap D) (Cs : ℝ), Nonempty (KernelExtension Φ Cs)) ∧
        ∀ (Φ : LimitMap D) (Cs : ℝ) (X : KernelExtension Φ Cs),
          pointPair.flow.parabolicBall basePoint ρ hb ⊆ range X.toSpaceTime := by
  obtain ⟨L, D, hC, hlo, hhi, -, -, hA, hρu, -, -, hU, -⟩ :=
    exists_chartRealization_of_chartFlows_uniformShape pointPair_setting basePoint_converges
      (mem_univ (-1 : ℝ)) (mem_univ (1 : ℝ)) (show (-1 : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 by norm_num) one_pos volume_zero_pos (φ₀ := id) strictMono_id
      (fun _ => onePointChart) (fun _ => rfl) (fun _ => (0 : EuclideanSpace ℝ (Fin 0)))
      (fun _ => mem_univ _) (fun _ => rfl) (fun _ => pointFlow_bounds)
      (fun _ _ _ => ⟨mem_univ _, univ_mem⟩)
  have h0 : (basePoint.time : ℝ) = 0 := rfl
  have hm : windowMargin (-1) (basePoint.time : ℝ) 1 (1 ^ 2 / 3) = 1 / 12 := by
    rw [h0]
    norm_num [windowMargin]
  rw [hm] at hlo hhi
  have hsh : D.UniformShape (1 / 12) (uniformLimitBallRadius 0 1)
      (4 * (1 ^ 2 / 3) / uniformRoomRadius 0 1 ^ 2) := ⟨hlo, hhi, hA, hρu, hU⟩
  have hc := centreRadius_pos.{0} (H := 0) (A' := 4 * (1 ^ 2 / 3) / uniformRoomRadius 0 1 ^ 2)
    (show (0 : ℝ) < 1 / 12 by norm_num) (uniformLimitBallRadius_pos (n := 0) one_pos)
  set ρ := Real.toNNReal (centreRadius.{0} 0 (1 / 12) (uniformLimitBallRadius 0 1)
    (4 * (1 ^ 2 / 3) / uniformRoomRadius 0 1 ^ 2)) with hρdef
  have hρ : 0 < ρ := Real.toNNReal_pos.2 hc
  have hb : (basePoint.time : ℝ) - ((ρ ^ 2 : ℝ≥0) : ℝ) ∈ pointPair.times :=
    pointPair_setting.fullyDefined none (mem_univ _)
  obtain ⟨Φ⟩ := D.exists_limitMap (D.massPos_of_dim_eq_zero fun k => hC.dim_eq k)
  obtain ⟨Cs, -, hX⟩ := Φ.exists_kernelExtension
  exact ⟨ρ, hρ, hb, pointPair.flow.parabolicBall_mem_nhds basePoint ρ hρ hb, L, D, hsh,
    ⟨Φ, Cs, hX⟩, fun Φ Cs X => X.parabolicBall_subset_range_of_uniformShape hsh hρ
      (Real.coe_toNNReal _ hc.le).le hb⟩

end Bamler.MetricFlow.SmoothConvergence.UniformCentreExamples

end
