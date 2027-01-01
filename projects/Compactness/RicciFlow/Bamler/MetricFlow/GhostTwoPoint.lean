/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.GhostExtensionChart
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelPositive
import RicciFlow.Bamler.MetricFlow.TwoPointFlowBounds
import RicciFlow.Bamler.MetricFlow.CorrespondenceTerminalRetentionCounterexample
import RicciFlow.Bamler.MetricFlow.ConjugateFlowWeakConvergence
import RicciFlow.Bamler.Spacetime.TimeIndependenceHConcentrated
import RicciFlow.Bamler.Spacetime.SliceTransitionDimZero

/-!
# `ghostTwoPoint`: a metric flow that does not attain initial data

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 9.12
(TeX l.4969–4990), Claim 9.12.1 and the base-time step of its proof (TeX l.5076–5080), which
cites Proposition 3.40(f) (TeX l.1428) for heat flows started at a chart time. Plan: scout S-GS;
flow: the ghost-sheet flow of S-TI3/V-TI3 in dimension `0`.

`ghostTwoPoint` is the ghost-point extension of Bamler's two-point flow `X_{100,2}` over
`(-∞, 0)` along its stationary uniform conjugate heat flow. Rows from times at most `1/50` later
are `W₁`-far (`≥ 1/10`) from the uniform measure, so the ghost line is a regular chart
(`ghostTwoPointChart`), while no row charges a ghost point:
- `not_initialDataAttainment_ghostTwoPoint`: the flow does not satisfy `InitialDataAttainment`;
  `regularPartHeatKernel_ghostTwoPoint_eq_zero`: `K(x; ·)` vanishes on the ghost line; hence
  `not_isHConcentrated_ghostTwoPoint`.
- `ghostTwoPoint_not_continuousWithinAt_pullback_sliceData`: the printed datum `ũ ≡ 1` on the
  chart slice gives a bounded heat flow, continuous at the base point, whose pullback is not
  continuous at the base time.
- The conclusion side holds: every regular chart with a point and a time has dimension `0`
  (`regularChart_dim_eq_zero_ghostTwoPoint`), so slice transitions are time independent and the
  regular part is a Ricci flow spacetime (`ghostTwoPointRegularPartSpacetime`).

Every theorem here is **P**.
-/

open Set Filter MeasureTheory Topology ProbabilityTheory
open scoped ENNReal NNReal BoundedContinuousFunction
open RicciFlow.Geometry

noncomputable section

namespace Bamler.MetricFlow

open GhostSlice

/-- `0 < 2`: the ghost distance of the witness (local instance; Thm 9.12, Claim 9.12.1, TeX
l.4969–4990; plan S-GS). -/
private theorem fact_zero_lt_two_ghost : Fact ((0 : ℝ) < 2) := ⟨two_pos⟩

attribute [local instance] fact_zero_lt_two_ghost

/-- **The base** (S-TI3/V-TI3; Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS): Bamler's
two-point flow `X_{100,2}` (Example 3.50) over `(-∞, 0)`. -/
abbrev ghostBase : MetricFlow.{0} (Iio (0 : ℝ)) :=
  twoPoint 100 2 TwoPointFlow.constantCondition_hundred two_pos (Iio 0)

/-- The uniform conjugate heat flow of the base (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan
S-GS). -/
def ghostBaseUniform : ghostBase.ConjugateHeatFlow where
  probability _ := TerminalRetentionCounterexample.m
  reproduction s t hst :=
    (TerminalRetentionCounterexample.kernel_uniform ((t : ℝ) - s) (sub_nonneg.mpr hst)).symm

/-- Base slices have diameter `2` (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
theorem ghostBase_dist_le (t : Iio (0 : ℝ)) (x y : ghostBase.Slice t) : dist x y ≤ 2 :=
  TwoPointFlow.dist_le zero_le_two x y

/-- `(-∞, 0)` has no least element (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
private theorem exists_lt_of_mem_Iio_zero : ∀ t ∈ Iio (0 : ℝ), ∃ s ∈ Iio (0 : ℝ), s < t :=
  fun t ht => ⟨t - 1, show t - 1 < 0 by linarith [mem_Iio.1 ht], by linarith⟩

/-- **The ghost-sheet flow** (S-TI3/V-TI3 in dimension `0`; Thm 9.12, Claim 9.12.1, TeX
l.4969–4990, l.5076–5080; plan S-GS): the two-point flow plus a ghost line at distance `2`. -/
def ghostTwoPoint : MetricFlow.{0} (Iio (0 : ℝ)) :=
  ghostExtension ghostBase ghostBaseUniform 2 ghostBase_dist_le

/-- **Ghost rows are separated** (Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS): `W₁(uniform,
ν_{y;b}) ≥ exp(-25 (c - b)) ≥ 1/2 ≥ 1/10` once `c - b ≤ 1/50`, by testing against the coordinate. -/
theorem ghostRowSeparated_ghostBase : GhostRowSeparated ghostBase ghostBaseUniform (1 / 10) := by
  intro b c hbc y hcb
  have hτ : (0 : ℝ) ≤ (c : ℝ) - b := sub_nonneg.2 hbc
  have h10 : ((1 / 10 : ℝ≥0) : ℝ) = 1 / 10 := by norm_num
  rw [h10] at hcb
  let f : TwoPointFlow.Slice 2 →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨Subtype.val, continuous_subtype_val⟩
  have h := ProbabilityMeasure.abs_integral_sub_le_mul_wassersteinOnePrimal
    (ghostBaseUniform.probability b) (ghostBase.kernelProbability b c hbc y) f
    (LipschitzWith.subtype_val _)
  have h1 : ∫ z, f z ∂(ghostBaseUniform.probability b : Measure (ghostBase.Slice b)) = 0 := by
    change ∫ z, (z : ℝ) ∂(ProbabilityMeasure.uniformPair (TwoPointFlow.plus 2)
      (TwoPointFlow.minus 2) : Measure (TwoPointFlow.Slice 2)) = 0
    rw [ProbabilityMeasure.integral_uniformPair]
    simp [TwoPointFlow.plus, TwoPointFlow.minus]
  have h2 : ∫ z, f z ∂(ghostBase.kernelProbability b c hbc y : Measure (ghostBase.Slice b)) =
      Real.exp (-(100 * ((c : ℝ) - b)) / 2 ^ 2) * y := by
    change ∫ z, (z : ℝ) ∂TwoPointFlow.kernel 100 2 ((c : ℝ) - b) y = _
    rw [TwoPointFlow.integral_kernel (by norm_num) hτ]
    simp only [TwoPointFlow.coe_swap, TwoPointFlow.weight]
    ring
  rw [h1, h2, zero_sub, abs_neg, abs_mul, TwoPointFlow.abs_coe, abs_of_pos (Real.exp_pos _),
    ENNReal.coe_one, one_mul] at h
  refine le_trans ?_ h
  rw [← ENNReal.ofReal_coe_nnreal, h10, abs_two]
  refine ENNReal.ofReal_le_ofReal ?_
  have := Real.add_one_le_exp (-(100 * ((c : ℝ) - b)) / 2 ^ 2)
  linarith

/-- **The ghost-line chart of the witness** (Def 9.11 (2)–(5); Thm 9.12, Claim 9.12.1, TeX
l.4969–4990; plan S-GS). -/
def ghostTwoPointChart : ghostTwoPoint.RegularChart :=
  ghostChart ghostBase ghostBaseUniform 2 ghostBase_dist_le ordConnected_Iio
    exists_lt_of_mem_Iio_zero ⟨1 / 10, by norm_num, ghostRowSeparated_ghostBase⟩

/-- The ghost point `(t, a_t)` of the witness (Thm 9.12, Claim 9.12.1, TeX l.5076–5080; plan
S-GS). -/
def ghostTwoPointGhost (t : Iio (0 : ℝ)) : ghostTwoPoint.SpaceTime :=
  ⟨t, ghostPoint ghostBase ghostBaseUniform 2 ghostBase_dist_le t⟩

/-- **Ghost points are regular** (Def 9.11; Thm 9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS). -/
theorem ghostTwoPointGhost_mem_regularPart (t : Iio (0 : ℝ)) :
    ghostTwoPointGhost t ∈ ghostTwoPoint.regularPart :=
  ghostTwoPointChart.isRegularPoint
    ((show ghostTwoPointChart.Carrier from (0 : EuclideanSpace ℝ (Fin 0))), ⟨t, t.2⟩)
    self_mem_nhdsWithin

/-- **Ghost points lie outside the intrinsic support** (Thm 9.12, Claim 9.12.1, TeX
l.5076–5080; plan S-GS). -/
theorem ghostTwoPointGhost_not_mem_sliceSupport (t : Iio (0 : ℝ)) :
    (ghostTwoPointGhost t).point ∉ ghostTwoPoint.sliceSupport t :=
  ghostPoint_not_mem_sliceSupport ghostBase ghostBaseUniform 2 ghostBase_dist_le t
    ⟨⟨(t : ℝ) / 2, mem_Iio.2 (by linarith [mem_Iio.1 t.2])⟩,
      show (t : ℝ) < t / 2 by linarith [mem_Iio.1 t.2]⟩

/-- **The ghost-sheet flow does not attain initial data** (Thm 9.12, Claim 9.12.1, the
base-time step TeX l.5076–5080; plan S-GS). -/
theorem not_initialDataAttainment_ghostTwoPoint : ¬ ghostTwoPoint.InitialDataAttainment :=
  fun hatt => ghostTwoPointGhost_not_mem_sliceSupport ⟨-1, by norm_num⟩
    (mem_sliceSupport_of_initialDataAttainment ordConnected_Iio exists_lt_of_mem_Iio_zero hatt
      (ghostTwoPointGhost_mem_regularPart ⟨-1, by norm_num⟩))

/-- **`InitialDataAttainment` fails for some metric flow** (Thm 9.12, Claim 9.12.1, TeX
l.5076–5080; plan S-GS). -/
theorem exists_not_initialDataAttainment :
    ∃ F : MetricFlow.{0} (Iio (0 : ℝ)), ¬ F.InitialDataAttainment :=
  ⟨ghostTwoPoint, not_initialDataAttainment_ghostTwoPoint⟩

/-- **The regular-part heat kernel vanishes on the ghost line** (Thm 9.12(f), Prop 3.40(f), TeX
l.1428, l.4969–4990; plan S-GS). -/
theorem regularPartHeatKernel_ghostTwoPoint_eq_zero (x : ghostTwoPoint.SpaceTime)
    (s : Iio (0 : ℝ)) (hsx : (s : ℝ) < x.time) :
    ghostTwoPoint.regularPartHeatKernel x (ghostTwoPointGhost s) = 0 :=
  le_antisymm
    (not_lt.1 fun h => ghostTwoPointGhost_not_mem_sliceSupport s
      ((regularPartHeatKernel_pos_iff_mem_sliceSupport ordConnected_Iio
        exists_lt_of_mem_Iio_zero (ghostTwoPointGhost_mem_regularPart s) hsx).1 h))
    (regularPartHeatKernel_nonneg ordConnected_Iio exists_lt_of_mem_Iio_zero
      (ghostTwoPointGhost_mem_regularPart s) hsx)

/-- **Combined form** (Thm 9.12(f), Claim 9.12.1, TeX l.4969–4990, l.5076–5080; plan S-GS): a
flow without `InitialDataAttainment` with a regular point at which `K(x; ·)` vanishes for every
later `x`. -/
theorem exists_not_initialDataAttainment_and_regularPartHeatKernel_eq_zero :
    ∃ F : MetricFlow.{0} (Iio (0 : ℝ)), ¬ F.InitialDataAttainment ∧
      ∃ y ∈ F.regularPart, ∀ x : F.SpaceTime, (y.time : ℝ) < x.time →
        F.regularPartHeatKernel x y = 0 :=
  ⟨ghostTwoPoint, not_initialDataAttainment_ghostTwoPoint, ghostTwoPointGhost ⟨-1, by norm_num⟩,
    ghostTwoPointGhost_mem_regularPart _, fun x hx =>
      regularPartHeatKernel_ghostTwoPoint_eq_zero x _ hx⟩

/-- **The ghost-sheet flow is not `H`-concentrated** for any `H` (Thm 9.12, Claim 9.12.1, TeX
l.4969–4990; plan S-GS). -/
theorem not_isHConcentrated_ghostTwoPoint (H : ℝ≥0) : ¬ ghostTwoPoint.IsHConcentrated H :=
  fun hH => not_initialDataAttainment_ghostTwoPoint (initialDataAttainment_of_isHConcentrated hH)

/-- **Step-faithful certificate** (Thm 9.12, Claim 9.12.1, the base-time step TeX l.5076–5080,
Prop 3.40(f) TeX l.1428; plan S-GS): for the printed datum `ũ ≡ 1` on the chart slice, the
bounded heat flow from `sliceData` is continuous at the base point but its pullback is not
continuous at the base time. -/
theorem ghostTwoPoint_not_continuousWithinAt_pullback_sliceData {t₀ : ℝ}
    (ht₀ : t₀ ∈ ghostTwoPointChart.times) (z : ghostTwoPointChart.Carrier) :
    ∃ u : (ghostTwoPoint.restrict (ghostTwoPointChart.times_inter_Ici_subset t₀)).HeatFlow,
      u.value ⟨t₀, ht₀, self_mem_Ici⟩ = ghostTwoPointChart.sliceData ht₀ (fun _ => 1) ∧
      (∀ t y, |u.value t y| ≤ 1) ∧
      ContinuousAt (u.value ⟨t₀, ht₀, self_mem_Ici⟩) (ghostTwoPointChart.slice ⟨t₀, ht₀⟩ z) ∧
      ¬ ContinuousWithinAt
        (fun q : ℝ × ghostTwoPointChart.Carrier =>
          ghostTwoPointChart.pullback (ghostTwoPointChart.times_inter_Ici_subset t₀) u q.1 q.2)
        ((ghostTwoPointChart.times ∩ Ici t₀) ×ˢ univ) (t₀, z) := by
  have hJ := ghostTwoPointChart.times_inter_Ici_subset t₀
  have ht₀' : t₀ < 0 := ht₀
  have hacc := isLeftAccumulationTime_of_leftOpen ordConnected_Iio exists_lt_of_mem_Iio_zero
    (ghostTwoPointChart.times_subset ht₀)
  set f := ghostTwoPointChart.sliceData ht₀ (fun _ => (1 : ℝ)) with hfdef
  have hf1 (q) : ‖f q‖ ≤ 1 := by
    rw [hfdef, RegularChart.sliceData]
    split_ifs <;> simp
  let s₀ : ↥(ghostTwoPointChart.times ∩ Ici t₀) := ⟨t₀, ht₀, self_mem_Ici⟩
  let u := heatFlowOfInitial (ghostTwoPoint.restrict hJ) s₀ (fun t => t.2.2) f
    (ghostTwoPointChart.measurable_sliceData ht₀ hacc continuous_const) 1 hf1
  have hu0 : u.value s₀ = f := heatFlowOfInitial_initial _ _ _ _ _ _ _
  refine ⟨u, hu0, fun t y => ?_, ?_, fun hcw => ?_⟩
  · have : IsProbabilityMeasure ((ghostTwoPoint.restrict hJ).kernel s₀ t t.2.2 y) :=
      ((ghostTwoPoint.restrict hJ).markov _ _ _).isProbabilityMeasure y
    change |∫ w, f w ∂(ghostTwoPoint.restrict hJ).kernel s₀ t t.2.2 y| ≤ 1
    rw [← Real.norm_eq_abs]
    simpa using norm_integral_le_of_norm_le_const
      (μ := (ghostTwoPoint.restrict hJ).kernel s₀ t t.2.2 y) (Eventually.of_forall hf1)
  · rw [hu0]
    exact ghostTwoPointChart.continuousAt_sliceData ht₀ hacc continuous_const z
  -- the pullback is `1` at `(t₀, z)` and `0` at later times
  have hval0 : ghostTwoPointChart.pullback hJ u t₀ z = 1 := by
    rw [ghostTwoPointChart.pullback_of_mem hJ u ⟨ht₀, self_mem_Ici⟩ ht₀]
    change u.value s₀ (ghostTwoPointChart.slice ⟨t₀, ht₀⟩ z) = 1
    rw [hu0]
    exact ghostTwoPointChart.sliceData_slice ht₀ _ z
  have hval (t : ℝ) (ht : t ∈ Ioo t₀ 0) : ghostTwoPointChart.pullback hJ u t z = 0 := by
    rw [ghostTwoPointChart.pullback_of_mem hJ u ⟨ht.2, ht.1.le⟩ ht.2]
    change ∫ w, f w ∂ghostRow ghostBase ghostBaseUniform 2 ⟨t₀, ht₀⟩ ⟨t, ht.2⟩ ht.1.le ghost = 0
    refine (integral_ghostRow_ghost (G := ghostBase) (m := ghostBaseUniform) (s := ⟨t₀, ht₀'⟩)
      (t := ⟨t, ht.2⟩) ht.1.le ht.1 f).trans
      ((integral_congr_ae (ae_of_all _ fun w => ?_)).trans (integral_zero _ _))
    have hnr : (old 2 w : ghostTwoPoint.Slice ⟨t₀, ht₀⟩) ∉
        range (ghostTwoPointChart.slice ⟨t₀, ht₀⟩) := by
      rintro ⟨a, ha⟩
      exact old_ne_ghost w ha.symm
    simp only [hfdef, RegularChart.sliceData]
    exact dite_eq_right_of_eq_false (eq_false hnr)
  have hcl : (t₀, z) ∈ closure (Ioo t₀ 0 ×ˢ {z}) := by
    rw [closure_prod_eq, closure_Ioo ht₀'.ne, closure_singleton]
    exact ⟨⟨le_rfl, ht₀'.le⟩, rfl⟩
  have h := closure_mono (s := (fun q : ℝ × ghostTwoPointChart.Carrier =>
      ghostTwoPointChart.pullback hJ u q.1 q.2) '' (Ioo t₀ 0 ×ˢ {z})) (t := {0}) ?_
    ((hcw.mono (prod_mono (fun t ht => ⟨ht.2, ht.1.le⟩) (subset_univ _))).mem_closure_image hcl)
  · rw [closure_singleton, mem_singleton_iff, hval0] at h
    exact one_ne_zero h
  · rintro _ ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩
    exact (congrArg (ghostTwoPointChart.pullback hJ u t) (mem_singleton_iff.1 hw)).trans
      (hval t ht)

/-- **Every regular chart of the witness with a point and a time has dimension `0`** (Def 9.11; Thm
9.12, Claim 9.12.1, TeX l.4969–4990; plan S-GS): slices are finite and slice maps injective, so the
chart manifold is finite, hence discrete. The time guard is needed: a chart with empty time set may
have any dimension. -/
theorem regularChart_dim_eq_zero_ghostTwoPoint (φ : ghostTwoPoint.RegularChart)
    (_ : φ.Carrier) (_ : φ.times) : φ.dim = 0 := by
  have : Finite (ghostTwoPoint.Slice ⟨‹φ.times›, φ.times_subset ‹φ.times›.2⟩) :=
    inferInstanceAs (Finite (Option (TwoPointFlow.Slice 2)))
  have : Finite φ.Carrier := Finite.of_injective _ (φ.injective_slice ‹φ.times›)
  by_contra hn
  exact not_isOpen_singleton_of_ne_zero hn ‹φ.Carrier› (isOpen_discrete _)

/-- **Slice transitions of the witness are time independent** (Thm 9.12, Claim 9.12.1, TeX
l.4969–4990; plan S-GS). -/
theorem transitionsTimeIndependent_ghostTwoPoint : ghostTwoPoint.TransitionsTimeIndependent :=
  transitionsTimeIndependent_of_forall_dim_eq_zero regularChart_dim_eq_zero_ghostTwoPoint

/-- **The regular part of the witness is a Ricci flow spacetime** (the conclusion of
Thm 9.12(a), TeX l.4969–4990; plan S-GS). -/
def ghostTwoPointRegularPartSpacetime :
    RicciFlowSpacetime (Iio (0 : ℝ)) ghostTwoPoint.regularPart :=
  ghostTwoPoint.regularPartSpacetimeOfTransitionsTimeIndependent ordConnected_Iio
    ⟨-2, by norm_num, -1, by norm_num, by norm_num⟩ transitionsTimeIndependent_ghostTwoPoint

end Bamler.MetricFlow
