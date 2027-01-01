/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Heat.BlowUpChart
import RicciFlow.Analysis.Heat.BlowUpMoments
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-!
# The chart variance bound: `4 dim M ≤ H`

The analytic core of the direct second-moment proof of journal Proposition 9.18 (Bamler,
*Compactness theory of the space of super Ricci flows*, Inventiones 2023, `Prop_H_dim_bound`; see
the project notes), stated on a
single manifold, without metric flows.

## Setting

`M` is a boundaryless, Hausdorff, σ-compact manifold with a metric family `g` smooth on a closed
slab `[c, d]`, `p ∈ M` and `t ∈ (c, d)`. A nonnegative classical conjugate heat solution `v` on
every `[c', d'] ⊆ (c, t)` gives measures `μ_s = v_s dg_s` of mass at most `1`, which concentrate
at `p` as `s ↗ t` (every neighbourhood of `p` eventually has mass at least `1 - ε`). A family
`δ_s` of pair distances (in the application `δ_s(a, b) = d_s(φ_s a, φ_s b)`) satisfies, at times
`s` of a set `S` accumulating at `t` from the left:
- the variance bound `∫∫ δ_s² dμ_s dμ_s ≤ H (t - s)`;
- chart-ball agreement: if the chart ball `B_{g_s}(a, ρ)` lies in a compact set and
  `δ_s(a, b) < ρ`, then `d_{g_s}(a, b) ≤ δ_s(a, b)`.

## Main result

- `four_mul_finrank_le_of_chart_variance`: `4 dim M ≤ H`.

## Proof

For `κ < 1` and `δ > 0`: the uniform chart distance comparison (`riemannianEDistOf_chart_escape`)
and chart-ball agreement give `δ_s(a, b) ≥ κ |y(a) - y(b)|` on the support of a bump `χ` at `p`,
`y = L (e(·) - e(p))`; the moments `m₀ = ∫ χ dμ_s`, `q = ∫ χ |y|² dμ_s`, `m_k = ∫ χ y_k dμ_s`
satisfy `m₀ ≥ 1 - ε`, `q ≥ (2n - δ - Cε)(t - s)` (the Laplacian of `χ |y|²` is `2n` at `p`) and
`|m_k| ≤ C (t - s)`; the double-integral identity gives
`∫∫ χχ |y(a) - y(b)|² = 2 m₀ q - 2 Σ m_k²`. Hence
`H (t - s) ≥ κ² (2 (1 - ε)(2n - δ - Cε)(t - s) - C (t - s)²)`; let `s ↗ t` in `S`, then `ε → 0`,
`δ → 0` and `κ → 1`.
-/

open Set Filter MeasureTheory Topology Manifold Bundle
open DifferentialGeometry DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection (LeviCivita)
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.SmoothKernel (IsConjugateHeatOn borelOf borelSpace_borelOf)
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace RicciFlow.Analysis.Heat.BlowUp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

section Region

omit [IsManifold I ∞ M] in
/-- The closed `L`-ball of radius `R` around the centre of the chart. -/
private theorem isCompact_chartBall (p : M) (L : E ≃L[ℝ] F) (R : ℝ) :
    IsCompact {z : E | ‖L (z - extChartAt I p p)‖ ≤ R} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact isClosed_le (continuous_norm.comp (L.continuous.comp
      (continuous_id.sub continuous_const))) continuous_const
  · refine (Metric.isBounded_closedBall (x := extChartAt I p p)
      (r := ‖(L.symm : F →L[ℝ] E)‖ * R)).subset fun z hz => ?_
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc ‖z - extChartAt I p p‖ = ‖(L.symm : F →L[ℝ] E) (L (z - extChartAt I p p))‖ := by simp
      _ ≤ ‖(L.symm : F →L[ℝ] E)‖ * ‖L (z - extChartAt I p p)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖(L.symm : F →L[ℝ] E)‖ * R := mul_le_mul_of_nonneg_left hz (norm_nonneg _)

/-- **A uniform chart region.** For a metric family smooth on `[c, d]`, an interior time `t`, an
isometry `L` of the chart Gram form of `g_t` at `p` and `0 ≤ κ < 1`, there are `R, τ > 0` such
that the closed `L`-ball of radius `R` lies in the chart target and
`κ² |L (De(y) v)|² ≤ g_s(y)(v, v)` on the corresponding chart region for `|s - t| < τ`. -/
theorem exists_chartRegion [I.Boundaryless] {g : ℝ → SmoothRiemannianMetric I M} {c d : ℝ}
    (hcd : c ≤ d) (hg : MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g) {t : ℝ}
    (hct : c < t) (htd : t < d) (p : M) (L : E ≃L[ℝ] F)
    (hL : ∀ w, ‖L w‖ ^ 2 = chartGramForm (g t) p p w w) {κ : ℝ} (hκ0 : 0 ≤ κ) (hκ : κ < 1) :
    ∃ R, 0 < R ∧ ∃ τ, 0 < τ ∧
      (∀ z, ‖L (z - extChartAt I p p)‖ ≤ R → z ∈ (extChartAt I p).target) ∧
      ∀ s ∈ Ioo (t - τ) (t + τ), ∀ y ∈ (extChartAt I p).source,
        ‖L (extChartAt I p y - extChartAt I p p)‖ ≤ R → ∀ v : TangentSpace I y,
          κ ^ 2 * ‖L (mfderiv I 𝓘(ℝ, E) (extChartAt I p) y v)‖ ^ 2 ≤ (g s).inner y v v := by
  set e := extChartAt I p with he
  have hb : (trivializationAt E (TangentSpace I) p).baseSet ∈ 𝓝 p :=
    (trivializationAt E (TangentSpace I) p).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' p)
  have hslab : Icc c d ×ˢ (trivializationAt E (TangentSpace I) p).baseSet ∈ 𝓝 (t, p) :=
    prod_mem_nhds (Icc_mem_nhds hct htd) hb
  have hcont (i j : Fin (Module.finrank ℝ E)) :
      Tendsto (fun q : ℝ × M => chartGramMatrix (g q.1) p q.2 i j) (𝓝 (t, p))
        (𝓝 (chartGramMatrix (g t) p p i j)) :=
    ((hg.chartGramMatrix_continuousOn_carrier p i j).continuousAt hslab).tendsto
  have hev := eventually_sq_mul_le_toBilin (chartModelBasis E) hcont L hL hκ0 hκ
  obtain ⟨T, hT, U, hU, hTU⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨τ, hτ, hτT⟩ := Metric.mem_nhds_iff.1 hT
  -- a ball in the chart target whose preimage lies in `U ∩ (chartAt H p).source`
  have hW : e.target ∩ e.symm ⁻¹' (U ∩ (chartAt H p).source) ∈ 𝓝 (e p) := by
    refine inter_mem ((isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p)) ?_
    have hc : ContinuousAt e.symm (e p) := continuousAt_extChartAt_symm p
    refine hc.preimage_mem_nhds ?_
    rw [e.left_inv (mem_extChartAt_source p)]
    exact inter_mem hU (chart_source_mem_nhds H p)
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 hW
  set CL := ‖(L.symm : F →L[ℝ] E)‖
  set R := r / (2 * (CL + 1)) with hRdef
  have hR : 0 < R := div_pos hr (by positivity)
  have hball : ∀ z, ‖L (z - e p)‖ ≤ R → z ∈ Metric.ball (e p) r := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖z - e p‖ = ‖(L.symm : F →L[ℝ] E) (L (z - e p))‖ := by simp
      _ ≤ CL * ‖L (z - e p)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ CL * R := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
      _ < r := by
          rw [hRdef, mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg (L.symm : F →L[ℝ] E)]
  refine ⟨R, hR, τ, hτ, fun z hz => (hrW (hball z hz)).1, ?_⟩
  intro s hs y hy hyR v
  have hyU : e.symm (e y) ∈ U ∩ (chartAt H p).source := (hrW (hball _ hyR)).2
  rw [e.left_inv hy] at hyU
  have hsT : s ∈ T := hτT (by rw [Real.ball_eq_Ioo]; exact hs)
  have h := hTU (show (s, y) ∈ T ×ˢ U from ⟨hsT, hyU.1⟩) (mfderiv I 𝓘(ℝ, E) e y v)
  rw [inner_eq_chartGramForm (g s) p hyU.2 v]
  exact h

omit [IsManifold I ∞ M] in
/-- **A bump function inside the chart region**: a smooth bump at `p` whose support lies in the
chart domain, in the `L`-ball of radius `R / 3`. -/
theorem exists_bump_subset [T2Space M] (p : M) (L : E ≃L[ℝ] F) {R : ℝ} (hR : 0 < R)
    (hZ : ∀ z, ‖L (z - extChartAt I p p)‖ ≤ R → z ∈ (extChartAt I p).target) :
    ∃ χ : SmoothBumpFunction I p, ∀ a ∈ tsupport χ,
      a ∈ (extChartAt I p).source ∧ ‖L (extChartAt I p a - extChartAt I p p)‖ < R / 3 := by
  set e := extChartAt I p with he
  set CL := ‖(L : E →L[ℝ] F)‖
  set r := R / (6 * (CL + 1)) with hrdef
  have hr : 0 < r := div_pos hR (by positivity)
  have hsmall : ∀ z ∈ Metric.closedBall (e p) r, ‖L (z - e p)‖ < R / 3 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    calc ‖L (z - e p)‖ ≤ CL * ‖z - e p‖ := (L : E →L[ℝ] F).le_opNorm _
      _ ≤ CL * r := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
      _ < R / 3 := by
          rw [hrdef, mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [norm_nonneg (L : E →L[ℝ] F)]
  let χ : SmoothBumpFunction I p :=
    ⟨⟨r / 2, r, half_pos hr, half_lt_self hr⟩, fun z hz =>
      hZ z (le_of_lt ((hsmall z hz.1).trans (by linarith)))⟩
  refine ⟨χ, fun a ha => ?_⟩
  obtain ⟨z, ⟨hz, -⟩, rfl⟩ := χ.tsupport_subset_symm_image_closedBall ha
  have hzt : z ∈ e.target := hZ z (le_of_lt ((hsmall z hz).trans (by linarith)))
  refine ⟨e.map_target hzt, ?_⟩
  rw [e.right_inv hzt]
  exact hsmall z hz

/-- **The pair-distance lower bound on the chart region.** Under the region condition for `g`,
if a pair distance `δ` dominates `d_g` whenever it is below the radius of a chart ball lying in a
compact set, then `δ(a, b) ≥ κ |L (e(b) - e(a))|` for `a, b` in the `L`-ball of radius `R / 3`. -/
theorem ofReal_mul_le_of_chartRegion [T2Space M] (g : SmoothRiemannianMetric I M) (p : M)
    (L : E ≃L[ℝ] F) {R κ : ℝ} (hκ : 0 < κ)
    (hZ : ∀ z, ‖L (z - extChartAt I p p)‖ ≤ R → z ∈ (extChartAt I p).target)
    (hG : ∀ y ∈ (extChartAt I p).source, ‖L (extChartAt I p y - extChartAt I p p)‖ ≤ R →
      ∀ v : TangentSpace I y,
        κ ^ 2 * ‖L (mfderiv I 𝓘(ℝ, E) (extChartAt I p) y v)‖ ^ 2 ≤ g.inner y v v)
    {δ : M → M → ℝ≥0∞}
    (hδ : ∀ a b (ρ : ℝ), (∃ K, IsCompact K ∧ riemannianBallOf g a ρ ⊆ K) →
      δ a b < ENNReal.ofReal ρ → riemannianEDistOf g a b ≤ δ a b)
    {a b : M} (ha : a ∈ (extChartAt I p).source)
    (haR : ‖L (extChartAt I p a - extChartAt I p p)‖ < R / 3)
    (hbR : ‖L (extChartAt I p b - extChartAt I p p)‖ < R / 3) :
    ENNReal.ofReal (κ * ‖L (extChartAt I p b - extChartAt I p a)‖) ≤ δ a b := by
  set e := extChartAt I p with he
  set ρ := κ * (2 * R / 3) with hρdef
  have hab : ‖L (e b - e a)‖ < 2 * R / 3 := by
    calc ‖L (e b - e a)‖ = ‖L (e b - e p) - L (e a - e p)‖ := by
          rw [← map_sub, sub_sub_sub_cancel_right]
      _ ≤ ‖L (e b - e p)‖ + ‖L (e a - e p)‖ := norm_sub_le _ _
      _ < 2 * R / 3 := by linarith
  have hρ_le : ρ ≤ κ * (R - ‖L (e a - e p)‖) := by
    rw [hρdef]
    exact mul_le_mul_of_nonneg_left (by linarith) hκ.le
  -- the chart ball of radius `ρ` around `a` lies in a compact set
  have hK : ∃ K, IsCompact K ∧ riemannianBallOf g a ρ ⊆ K := by
    refine ⟨e.symm '' {z | ‖L (z - e p)‖ ≤ R},
      (isCompact_chartBall p L R).image_of_continuousOn
        ((continuousOn_extChartAt_symm p).mono hZ), fun a' ha' => ?_⟩
    have hd : riemannianEDistOf g a a' < ENNReal.ofReal (κ * (R - ‖L (e a - e p)‖)) :=
      lt_of_lt_of_le ha' (ENNReal.ofReal_le_ofReal hρ_le)
    obtain ⟨ha's, ha'R, -⟩ := riemannianEDistOf_chart_escape g p L hκ hZ hG ha hd
    exact ⟨e a', le_of_lt ha'R, e.left_inv ha's⟩
  by_cases hlt : δ a b < ENNReal.ofReal ρ
  · have h1 := hδ a b ρ hK hlt
    have hd : riemannianEDistOf g a b < ENNReal.ofReal (κ * (R - ‖L (e a - e p)‖)) :=
      (h1.trans_lt hlt).trans_le (ENNReal.ofReal_le_ofReal hρ_le)
    obtain ⟨-, -, h2⟩ := riemannianEDistOf_chart_escape g p L hκ hZ hG ha hd
    exact h2.trans h1
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (not_lt.1 hlt)
    rw [hρdef]
    exact mul_le_mul_of_nonneg_left hab.le hκ.le

/-- **Small chart balls shrink uniformly into neighbourhoods.** For a metric family smooth on
`[c, d]`, an interior time `t` and a neighbourhood `V` of `p`, there are an open `W ⊆ V` and
`ρ, τ > 0` with `B_{g_s}(p, ρ) ⊆ W` for `|s - t| < τ`. -/
theorem exists_riemannianBallOf_subset [I.Boundaryless] [T2Space M]
    {g : ℝ → SmoothRiemannianMetric I M} {c d : ℝ} (hcd : c ≤ d)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g) {t : ℝ} (hct : c < t)
    (htd : t < d) (p : M) {V : Set M} (hV : V ∈ 𝓝 p) :
    ∃ W : Set M, IsOpen W ∧ W ⊆ V ∧ ∃ ρ, 0 < ρ ∧ ∃ τ, 0 < τ ∧
      ∀ s ∈ Ioo (t - τ) (t + τ), riemannianBallOf (g s) p ρ ⊆ W := by
  set e := extChartAt I p with he
  obtain ⟨L, hL⟩ := exists_chartIsometry (g t) p
  have hL' : ∀ w, ‖L w‖ ^ 2 = chartGramForm (g t) p p w w := fun w => by
    rw [← hL, real_inner_self_eq_norm_sq]
  obtain ⟨R, hR, τ, hτ, hZ, hG⟩ :=
    exists_chartRegion hcd hg hct htd p L hL' (κ := 1 / 2) (by norm_num) (by norm_num)
  have hVe : e.symm ⁻¹' V ∈ 𝓝 (e p) := by
    have hc : ContinuousAt e.symm (e p) := continuousAt_extChartAt_symm p
    refine hc.preimage_mem_nhds ?_
    rw [e.left_inv (mem_extChartAt_source p)]
    exact hV
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hVe
  set CL := ‖(L.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖
  set R' := min R (r / (CL + 1)) with hR'def
  have hR' : 0 < R' := lt_min hR (div_pos hr (by positivity))
  have hR'R : R' ≤ R := min_le_left _ _
  set W := e.source ∩ e ⁻¹' {z | ‖L (z - e p)‖ < R'}
  have hWo : IsOpen W := isOpen_extChartAt_preimage' p (isOpen_lt (continuous_norm.comp
    (L.continuous.comp (continuous_id.sub continuous_const))) continuous_const)
  have hWV : W ⊆ V := by
    rintro a ⟨ha, haR⟩
    have hball : e a ∈ Metric.ball (e p) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖e a - e p‖ = ‖(L.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)
            (L (e a - e p))‖ := by simp
        _ ≤ CL * ‖L (e a - e p)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ CL * R' := mul_le_mul_of_nonneg_left (le_of_lt haR) (norm_nonneg _)
        _ ≤ CL * (r / (CL + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg _)
        _ < r := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith [norm_nonneg (L.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)]
    have := hrV hball
    rwa [Set.mem_preimage, e.left_inv ha] at this
  refine ⟨W, hWo, hWV, (1 / 2) * R', by positivity, τ, hτ, fun s hs a ha => ?_⟩
  have hZ' : ∀ z, ‖L (z - e p)‖ ≤ R' → z ∈ e.target := fun z hz => hZ z (hz.trans hR'R)
  have hG' : ∀ y ∈ e.source, ‖L (e y - e p)‖ ≤ R' → ∀ v : TangentSpace I y,
      (1 / 2) ^ 2 * ‖L (mfderiv I 𝓘(ℝ, E) e y v)‖ ^ 2 ≤ (g s).inner y v v :=
    fun y hy hyR v => hG s hs y hy (hyR.trans hR'R) v
  have hd : riemannianEDistOf (g s) p a < ENNReal.ofReal ((1 / 2) * (R' - ‖L (e p - e p)‖)) := by
    rw [sub_self, map_zero, norm_zero, sub_zero]
    exact ha
  obtain ⟨has, haR, -⟩ := riemannianEDistOf_chart_escape (g s) p L (by norm_num) hZ' hG'
    (mem_extChartAt_source p) hd
  exact ⟨has, haR⟩

/-- **Uniform chart balls around points near the centre.** For a metric family smooth on
`[c, d]`, an interior time `t` and a neighbourhood `V` of `p`, there are an open `W ⊆ V`, a
neighbourhood `U₀` of `p`, a compact `K` and `r, τ > 0` with `B_{g_s}(q, r) ⊆ W ∩ K` for every
`q ∈ U₀` and `|s - t| < τ`. -/
theorem exists_riemannianBallOf_subset_of_mem [I.Boundaryless] [T2Space M]
    {g : ℝ → SmoothRiemannianMetric I M} {c d : ℝ} (hcd : c ≤ d)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g) {t : ℝ} (hct : c < t)
    (htd : t < d) (p : M) {V : Set M} (hV : V ∈ 𝓝 p) :
    ∃ W : Set M, IsOpen W ∧ W ⊆ V ∧ ∃ U₀ ∈ 𝓝 p, ∃ K : Set M, IsCompact K ∧ ∃ r, 0 < r ∧
      ∃ τ, 0 < τ ∧ ∀ s ∈ Ioo (t - τ) (t + τ), ∀ q ∈ U₀,
        riemannianBallOf (g s) q r ⊆ W ∩ K := by
  set e := extChartAt I p with he
  obtain ⟨L, hL⟩ := exists_chartIsometry (g t) p
  have hL' : ∀ w, ‖L w‖ ^ 2 = chartGramForm (g t) p p w w := fun w => by
    rw [← hL, real_inner_self_eq_norm_sq]
  obtain ⟨R, hR, τ, hτ, hZ, hG⟩ :=
    exists_chartRegion hcd hg hct htd p L hL' (κ := 1 / 2) (by norm_num) (by norm_num)
  have hVe : e.symm ⁻¹' V ∈ 𝓝 (e p) := by
    have hc : ContinuousAt e.symm (e p) := continuousAt_extChartAt_symm p
    refine hc.preimage_mem_nhds ?_
    rw [e.left_inv (mem_extChartAt_source p)]
    exact hV
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hVe
  set CL := ‖(L.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)‖
  set R' := min R (r / (CL + 1)) with hR'def
  have hR' : 0 < R' := lt_min hR (div_pos hr (by positivity))
  have hR'R : R' ≤ R := min_le_left _ _
  have hcont : Continuous fun z : E => ‖L (z - e p)‖ :=
    continuous_norm.comp (L.continuous.comp (continuous_id.sub continuous_const))
  set W := e.source ∩ e ⁻¹' {z | ‖L (z - e p)‖ < R'}
  have hWo : IsOpen W := isOpen_extChartAt_preimage' p (isOpen_lt hcont continuous_const)
  have hWV : W ⊆ V := by
    rintro a ⟨ha, haR⟩
    have hball : e a ∈ Metric.ball (e p) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖e a - e p‖ = ‖(L.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)
            (L (e a - e p))‖ := by simp
        _ ≤ CL * ‖L (e a - e p)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ CL * R' := mul_le_mul_of_nonneg_left (le_of_lt haR) (norm_nonneg _)
        _ ≤ CL * (r / (CL + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (norm_nonneg _)
        _ < r := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith [norm_nonneg (L.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)]
    have := hrV hball
    rwa [Set.mem_preimage, e.left_inv ha] at this
  set U₀ := e.source ∩ e ⁻¹' {z | ‖L (z - e p)‖ < R' / 2}
  have hU₀ : U₀ ∈ 𝓝 p := by
    refine (isOpen_extChartAt_preimage' p (isOpen_lt hcont continuous_const)).mem_nhds
      ⟨mem_extChartAt_source p, ?_⟩
    change ‖L (e p - e p)‖ < R' / 2
    rw [sub_self, map_zero, norm_zero]
    exact half_pos hR'
  have hZ' : ∀ z, ‖L (z - e p)‖ ≤ R' → z ∈ e.target := fun z hz => hZ z (hz.trans hR'R)
  refine ⟨W, hWo, hWV, U₀, hU₀, e.symm '' {z | ‖L (z - e p)‖ ≤ R'},
    (isCompact_chartBall p L R').image_of_continuousOn ((continuousOn_extChartAt_symm p).mono hZ'),
    R' / 4, by positivity, τ, hτ, fun s hs q hq a ha => ?_⟩
  have hG' : ∀ y ∈ e.source, ‖L (e y - e p)‖ ≤ R' → ∀ v : TangentSpace I y,
      (1 / 2) ^ 2 * ‖L (mfderiv I 𝓘(ℝ, E) e y v)‖ ^ 2 ≤ (g s).inner y v v :=
    fun y hy hyR v => hG s hs y hy (hyR.trans hR'R) v
  have hqR : ‖L (e q - e p)‖ < R' / 2 := hq.2
  have hd : riemannianEDistOf (g s) q a < ENNReal.ofReal ((1 / 2) * (R' - ‖L (e q - e p)‖)) :=
    lt_of_lt_of_le ha (ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨has, haR, -⟩ := riemannianEDistOf_chart_escape (g s) p L (by norm_num) hZ' hG' hq.1 hd
  exact ⟨⟨has, haR⟩, ⟨e a, le_of_lt haR, e.left_inv has⟩⟩

end Region

section Core

attribute [local instance] borelOf

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- A smooth map of normed spaces composed with a map smooth on a set is smooth on that set. -/
private theorem contDiff_comp_contMDiffOn {G G' : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedAddCommGroup G'] [NormedSpace ℝ G'] {k : ℕ∞ω} {φ : G → G'}
    {f : M → G} {U : Set M} (hφ : ContDiff ℝ k φ) (hf : ContMDiffOn I 𝓘(ℝ, G) k f U) :
    ContMDiffOn I 𝓘(ℝ, G') k (φ ∘ f) U :=
  fun x hx => hφ.comp_contMDiffWithinAt (hf x hx)

/-- The measures `v_s dg_s` on `M`. -/
def densityMeasure [T2Space M] [SigmaCompactSpace M] (g : ℝ → SmoothRiemannianMetric I M)
    (v : ℝ → M → ℝ) (s : ℝ) : Measure M :=
  (riemannianVolumeMeasure I M (g s)).withDensity fun x => ENNReal.ofReal (v s x)

/-- Integrals against `v_s dg_s` for a measurable nonnegative density. -/
theorem integral_densityMeasure [T2Space M] [SigmaCompactSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) (v : ℝ → M → ℝ) (s : ℝ) (hvm : Measurable (v s))
    (hv0 : ∀ x, 0 ≤ v s x) (f : M → ℝ) :
    ∫ x, f x ∂densityMeasure g v s = ∫ x, f x * v s x ∂riemannianVolumeMeasure I M (g s) := by
  have h := integral_withDensity_eq_integral_smul (μ := riemannianVolumeMeasure I M (g s))
    (f := fun x => (v s x).toNNReal) hvm.real_toNNReal f
  refine h.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (hv0 x), smul_eq_mul, mul_comm]

/-- A real-analysis limit: if `a ≤ H + b ε` for all `ε ∈ (0, 1)` with `b ≥ 0`, then `a ≤ H`. -/
private theorem le_of_forall_le_add_mul {a H b : ℝ} (hb : 0 ≤ b)
    (h : ∀ ε : ℝ, 0 < ε → ε < 1 → a ≤ H + b * ε) : a ≤ H := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  set ε := min (1 / 2) (η / (b + 1)) with hεdef
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hη (by linarith))
  have hε1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hbε : b * ε ≤ η := by
    calc b * ε ≤ b * (η / (b + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hb
      _ ≤ η := by
          rw [mul_div_assoc', div_le_iff₀ (by linarith)]
          nlinarith
  linarith [h ε hε hε1]


/-- The final arithmetic of the ε-step. -/
private theorem final_algebra {κ ε A C₀ Hc m₀ q Q SC τ : ℝ} (hC₀ : 0 ≤ C₀) (hε : 0 < ε)
    (hε1 : ε < 1)
    (hτ : 0 < τ) (hm₀ : 1 - ε ≤ m₀) (hq0 : 0 ≤ q) (hq : (A - (|A| + C₀) * ε) * τ ≤ q)
    (hQ : Q ≤ SC * τ ^ 2) (hvar : κ ^ 2 * (2 * m₀ * q - 2 * Q) ≤ Hc * τ)
    (hsmall : 2 * κ ^ 2 * SC * τ ≤ ε) :
    2 * κ ^ 2 * A ≤ Hc + (2 * κ ^ 2 * (2 * |A| + C₀) + 1) * ε := by
  set cε := A - (|A| + C₀) * ε with hcεdef
  have hκ2 : 0 ≤ κ ^ 2 := sq_nonneg κ
  have hm₀0 : 0 ≤ m₀ := by linarith
  have hmq : (1 - ε) * (cε * τ) ≤ m₀ * q := by
    rcases le_or_gt 0 cε with hc0 | hc0
    · calc (1 - ε) * (cε * τ) ≤ (1 - ε) * q := mul_le_mul_of_nonneg_left hq (by linarith)
        _ ≤ m₀ * q := mul_le_mul_of_nonneg_right hm₀ hq0
    · have : (1 - ε) * (cε * τ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (mul_nonpos_of_nonpos_of_nonneg hc0.le hτ.le)
      exact this.trans (mul_nonneg hm₀0 hq0)
  have h1 : κ ^ 2 * (2 * ((1 - ε) * (cε * τ)) - 2 * (SC * τ ^ 2)) ≤ Hc * τ := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hκ2) hvar
    linarith
  have h2 : (κ ^ 2 * (2 * ((1 - ε) * cε) - 2 * SC * τ)) * τ ≤ Hc * τ := by
    have : (κ ^ 2 * (2 * ((1 - ε) * cε) - 2 * SC * τ)) * τ =
        κ ^ 2 * (2 * ((1 - ε) * (cε * τ)) - 2 * (SC * τ ^ 2)) := by ring
    rw [this]
    exact h1
  have hfinal := le_of_mul_le_mul_right h2 hτ
  have hcεb : A - (2 * |A| + C₀) * ε ≤ (1 - ε) * cε := by
    have e1 : (1 - ε) * cε - (A - (2 * |A| + C₀) * ε) = (|A| - A) * ε + (|A| + C₀) * ε ^ 2 := by
      rw [hcεdef]; ring
    have e2 : 0 ≤ (|A| - A) * ε := mul_nonneg (sub_nonneg.2 (le_abs_self A)) hε.le
    have e3 : 0 ≤ (|A| + C₀) * ε ^ 2 := mul_nonneg (by positivity) (sq_nonneg ε)
    linarith
  have e4 : κ ^ 2 * (2 * ((1 - ε) * cε) - 2 * SC * τ) =
      2 * κ ^ 2 * ((1 - ε) * cε) - 2 * κ ^ 2 * SC * τ := by ring
  have e5 : 2 * κ ^ 2 * (A - (2 * |A| + C₀) * ε) ≤ 2 * κ ^ 2 * ((1 - ε) * cε) :=
    mul_le_mul_of_nonneg_left hcεb (by positivity)
  have e6 : (2 * κ ^ 2 * (2 * |A| + C₀) + 1) * ε =
      2 * κ ^ 2 * (2 * |A| + C₀) * ε + ε := by ring
  have e7 : 2 * κ ^ 2 * (A - (2 * |A| + C₀) * ε) =
      2 * κ ^ 2 * A - 2 * κ ^ 2 * (2 * |A| + C₀) * ε := by ring
  linarith

/-- The limits `δ' → 0` and `κ → 1`. -/
private theorem le_of_forall_sq_mul {N Hc : ℝ}
    (h : ∀ κ : ℝ, 0 < κ → κ < 1 → ∀ δ' : ℝ, 0 < δ' → κ ^ 2 * (N - 2 * δ') ≤ Hc) : N ≤ Hc := by
  have hκ : ∀ κ : ℝ, 0 < κ → κ < 1 → κ ^ 2 * N ≤ Hc := by
    intro κ hκ0 hκ1
    refine le_of_forall_pos_le_add fun η hη => ?_
    have h1 := h κ hκ0 hκ1 (η / 2) (half_pos hη)
    have hκ2 : κ ^ 2 ≤ 1 := by nlinarith
    have e1 : κ ^ 2 * (N - 2 * (η / 2)) = κ ^ 2 * N - κ ^ 2 * η := by ring
    have e2 : κ ^ 2 * η ≤ η := by nlinarith
    linarith
  have hlim : Tendsto (fun κ : ℝ => κ ^ 2 * N) (𝓝[<] 1) (𝓝 (1 ^ 2 * N)) :=
    ((continuous_pow 2).mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [one_pow, one_mul] at hlim
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with κ hκ'
  exact hκ κ hκ'.1 hκ'.2

/-- The chart coordinates `L (e(a) - e(p))`, `e = extChartAt I p`. -/
def chartIsoCoord (L : E ≃L[ℝ] F) (p a : M) : F :=
  L (extChartAt I p a - extChartAt I p p)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The chart coordinates vanish at the centre. -/
theorem chartIsoCoord_self (L : E ≃L[ℝ] F) (p : M) : chartIsoCoord (I := I) L p p = 0 := by
  simp [chartIsoCoord]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Differences of chart coordinates. -/
theorem chartIsoCoord_sub (L : E ≃L[ℝ] F) (p a b : M) :
    chartIsoCoord (I := I) L p a - chartIsoCoord (I := I) L p b =
      L (extChartAt I p a - extChartAt I p b) := by
  simp only [chartIsoCoord, ← map_sub, sub_sub_sub_cancel_right]

omit [FiniteDimensional ℝ E] in
/-- The chart coordinates are smooth on the chart domain. -/
theorem contMDiffOn_chartIsoCoord (L : E ≃L[ℝ] F) (p : M) :
    ContMDiffOn I 𝓘(ℝ, F) ∞ (chartIsoCoord (I := I) L p) (chartAt H p).source := by
  have h := contDiff_comp_contMDiffOn (I := I) (k := ∞)
    (φ := fun z : E => L (z - extChartAt I p p)) (f := extChartAt I p)
    (U := (chartAt H p).source) ((L : E →L[ℝ] F).contDiff.comp
      (contDiff_id.sub contDiff_const)) (contMDiffOn_extChartAt (n := ∞))
  exact h

/-- The weighted squared chart distance `χ |L (e(·) - e(p))|²` is smooth. -/
theorem contMDiff_bump_mul_normSq [T2Space M] {n : ℕ} {p : M} (χ : SmoothBumpFunction I p)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ fun a => χ a * ‖chartIsoCoord (I := I) L p a‖ ^ 2 := by
  simpa [smul_eq_mul] using
    χ.contMDiff_smul
      (contDiff_comp_contMDiffOn (contDiff_norm_sq ℝ) (contMDiffOn_chartIsoCoord L p))

/-- The weighted chart coordinate `χ y_k` is smooth. -/
theorem contMDiff_bump_mul_coord [T2Space M] {n : ℕ} {p : M} (χ : SmoothBumpFunction I p)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ fun a => χ a * chartIsoCoord (I := I) L p a k := by
  simpa [smul_eq_mul] using χ.contMDiff_smul (contDiff_comp_contMDiffOn
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff
    (contMDiffOn_chartIsoCoord L p))

/-- The weighted squared chart coordinate `χ y_k²` is smooth. -/
theorem contMDiff_bump_mul_coord_sq [T2Space M] {n : ℕ} {p : M} (χ : SmoothBumpFunction I p)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ fun a => χ a * chartIsoCoord (I := I) L p a k ^ 2 := by
  simpa [smul_eq_mul] using χ.contMDiff_smul (contDiff_comp_contMDiffOn
    ((contDiff_id.pow 2).comp (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ]
      ℝ).contDiff) (contMDiffOn_chartIsoCoord L p))

/-- **The chart probe.** For a metric family smooth on `[c, d]`, an interior time `t`, `0 < κ < 1`
and `δ' > 0` there are an isometry `L` of the chart Gram form of `g_t` at `p`, a chart region
`R, τ₁` as in `exists_chartRegion`, a bump `χ` at `p` supported in the `L`-ball of radius
`R / 3`, an open neighbourhood `U` of `p` on which `χ = 1`, and `τ₂ > 0` such that
`Δ_{g_σ}(χ |y|²) > 2 dim M - δ'` on `U` for `|σ - t| < τ₂`. -/
theorem exists_chartProbe [I.Boundaryless] [T2Space M] {g : ℝ → SmoothRiemannianMetric I M}
    {c d : ℝ} (hcd : c ≤ d) (hg : MetricFamilySmoothOn (RealTimeInterval.closed c d hcd) g)
    {t : ℝ} (hct : c < t) (htd : t < d) (p : M) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ < 1) {δ' : ℝ}
    (hδ' : 0 < δ') :
    ∃ (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (R τ₁ : ℝ)
      (χ : SmoothBumpFunction I p) (U : Set M) (τ₂ : ℝ), 0 < R ∧ 0 < τ₁ ∧
      (∀ z, ‖L (z - extChartAt I p p)‖ ≤ R → z ∈ (extChartAt I p).target) ∧
      (∀ s ∈ Ioo (t - τ₁) (t + τ₁), ∀ y ∈ (extChartAt I p).source,
        ‖L (extChartAt I p y - extChartAt I p p)‖ ≤ R → ∀ v : TangentSpace I y,
          κ ^ 2 * ‖L (mfderiv I 𝓘(ℝ, E) (extChartAt I p) y v)‖ ^ 2 ≤ (g s).inner y v v) ∧
      (∀ a ∈ tsupport χ, a ∈ (extChartAt I p).source ∧
        ‖L (extChartAt I p a - extChartAt I p p)‖ < R / 3) ∧
      IsOpen U ∧ p ∈ U ∧ (∀ a ∈ U, χ a = 1) ∧ 0 < τ₂ ∧
      ∀ σ ∈ Ioo (t - τ₂) (t + τ₂), ∀ x ∈ U, 2 * (Module.finrank ℝ E : ℝ) - δ' <
        laplacian (LeviCivita (g σ)) (g σ)
          (fun a => χ a * ‖chartIsoCoord (I := I) L p a‖ ^ 2) x := by
  obtain ⟨L, hL⟩ := exists_chartIsometry (g t) p
  have hL' : ∀ w, ‖L w‖ ^ 2 = chartGramForm (g t) p p w w := fun w => by
    rw [← hL, real_inner_self_eq_norm_sq]
  obtain ⟨R, hR, τ₁, hτ₁, hZ, hG⟩ := exists_chartRegion hcd hg hct htd p L hL' hκ0.le hκ1
  obtain ⟨χ, hχ⟩ := exists_bump_subset p L hR hZ
  have hf₀ := contMDiff_bump_mul_normSq (I := I) χ L
  have hfp : (fun a => χ a * ‖chartIsoCoord (I := I) L p a‖ ^ 2) =ᶠ[𝓝 p]
      fun a => ‖L (extChartAt I p a - extChartAt I p p)‖ ^ 2 := by
    filter_upwards [χ.eventuallyEq_one] with a ha
    simp only [ha, Pi.one_apply, one_mul, chartIsoCoord]
  have hlap_t := laplacian_chartSqDist_center (g t) p
    (L : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) hL hf₀ hfp
  have hcontAt := (continuousOn_laplacian_of_metricFamilySmoothOn hcd hg hf₀).continuousAt
    (x := (t, p)) (prod_mem_nhds (Ioo_mem_nhds hct htd) univ_mem)
  have hev2 : ∀ᶠ q in 𝓝 (t, p), 2 * (Module.finrank ℝ E : ℝ) - δ' <
      laplacian (LeviCivita (g q.1)) (g q.1)
        (fun a => χ a * ‖chartIsoCoord (I := I) L p a‖ ^ 2) q.2 :=
    hcontAt.eventually (lt_mem_nhds (by
      change _ < laplacian (LeviCivita (g t)) (g t) _ p
      rw [hlap_t]; linarith))
  obtain ⟨T₂, hT₂, U₂, hU₂, hTU₂⟩ := mem_nhds_prod_iff.1 hev2
  obtain ⟨τ₂, hτ₂, hτT₂⟩ := Metric.mem_nhds_iff.1 hT₂
  have hU₂χ : U₂ ∩ {a | χ a = 1} ∈ 𝓝 p := inter_mem hU₂ (by
    filter_upwards [χ.eventuallyEq_one] with a ha using ha)
  obtain ⟨U, hUsub, hUo, hpU⟩ := mem_nhds_iff.1 hU₂χ
  have hlast : ∀ σ ∈ Ioo (t - τ₂) (t + τ₂), ∀ x ∈ U, 2 * (Module.finrank ℝ E : ℝ) - δ' <
      laplacian (LeviCivita (g σ)) (g σ) (fun a => χ a * ‖chartIsoCoord (I := I) L p a‖ ^ 2) x := by
    intro σ hσ x hx
    have hσ' : σ ∈ Metric.ball t τ₂ := by rw [Real.ball_eq_Ioo]; exact hσ
    have h := hTU₂ (mk_mem_prod (hτT₂ hσ') (hUsub hx).1)
    exact h
  have hone : ∀ a ∈ U, χ a = 1 := fun a ha => (hUsub ha).2
  exact ⟨L, R, τ₁, χ, U, τ₂, hR, hτ₁, hZ, hG, hχ, hUo, hpU, hone, hτ₂, hlast⟩

/-- **The pointwise bound for the variance integrand.** On the chart region at a time where chart
balls agree, `κ² χ(a) χ(b) Σ_k (y_k(a) - y_k(b))² ≤ δ(a, b)²`. -/
theorem ofReal_bump_sum_sq_le [T2Space M] {n : ℕ} (g : SmoothRiemannianMetric I M) (p : M)
    (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin n)) {R κ : ℝ} (hκ : 0 < κ)
    (hZ : ∀ z, ‖L (z - extChartAt I p p)‖ ≤ R → z ∈ (extChartAt I p).target)
    (hG : ∀ y ∈ (extChartAt I p).source, ‖L (extChartAt I p y - extChartAt I p p)‖ ≤ R →
      ∀ v : TangentSpace I y,
        κ ^ 2 * ‖L (mfderiv I 𝓘(ℝ, E) (extChartAt I p) y v)‖ ^ 2 ≤ g.inner y v v)
    {δ : M → M → ℝ≥0∞}
    (hδ : ∀ a b (ρ : ℝ), (∃ K, IsCompact K ∧ riemannianBallOf g a ρ ⊆ K) →
      δ a b < ENNReal.ofReal ρ → riemannianEDistOf g a b ≤ δ a b)
    (χ : SmoothBumpFunction I p) (hχ : ∀ a ∈ tsupport χ, a ∈ (extChartAt I p).source ∧
        ‖L (extChartAt I p a - extChartAt I p p)‖ < R / 3) (a b : M) :
    ENNReal.ofReal (κ ^ 2 * (χ a * χ b *
      ∑ k, (chartIsoCoord (I := I) L p a k - chartIsoCoord (I := I) L p b k) ^ 2)) ≤ δ a b ^ 2 := by
  by_cases hab : a ∈ tsupport χ ∧ b ∈ tsupport χ
  · obtain ⟨ha, haR⟩ := hχ a hab.1
    obtain ⟨-, hbR⟩ := hχ b hab.2
    have hreg := ofReal_mul_le_of_chartRegion g p L hκ hZ hG hδ ha haR hbR
    set X := ‖L (extChartAt I p b - extChartAt I p a)‖ with hXdef
    have hsum :
        ∑ k, (chartIsoCoord (I := I) L p a k - chartIsoCoord (I := I) L p b k) ^ 2 = X ^ 2 := by
      rw [hXdef, ← norm_neg, ← map_neg, neg_sub, ← chartIsoCoord_sub (I := I) L p a b,
        EuclideanSpace.real_norm_sq_eq]
      rfl
    rw [hsum]
    have hχab : χ a * χ b ≤ 1 :=
      (mul_le_mul χ.le_one χ.le_one χ.nonneg zero_le_one).trans_eq (one_mul 1)
    have h1 : κ ^ 2 * (χ a * χ b * X ^ 2) ≤ (κ * X) ^ 2 := by
      have := mul_le_mul_of_nonneg_right hχab (sq_nonneg X)
      calc κ ^ 2 * (χ a * χ b * X ^ 2) ≤ κ ^ 2 * (1 * X ^ 2) :=
            mul_le_mul_of_nonneg_left this (sq_nonneg κ)
        _ = (κ * X) ^ 2 := by ring
    calc ENNReal.ofReal (κ ^ 2 * (χ a * χ b * X ^ 2)) ≤ ENNReal.ofReal ((κ * X) ^ 2) :=
          ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal (κ * X) ^ 2 := ENNReal.ofReal_pow (mul_nonneg hκ.le (norm_nonneg _)) 2
      _ ≤ δ a b ^ 2 := pow_le_pow_left₀ bot_le hreg 2
  · have h0 : χ a * χ b = 0 := by
      rcases not_and_or.1 hab with ha | hb
      · rw [image_eq_zero_of_notMem_tsupport ha, zero_mul]
      · rw [image_eq_zero_of_notMem_tsupport hb, mul_zero]
    rw [h0, zero_mul, mul_zero, ENNReal.ofReal_zero]
    exact bot_le

/-- Slices of a conjugate heat solution on every `[c', d'] ⊆ (c, t)` are continuous on `(c, t)`. -/
theorem continuous_slice_of_isConjugateHeatOn {g : ℝ → SmoothRiemannianMetric I M} {c t : ℝ}
    {v : ℝ → M → ℝ} (hv : ∀ a b, c < a → a ≤ b → b < t → IsConjugateHeatOn g a b v) {s : ℝ}
    (hs : s ∈ Ioo c t) : Continuous (v s) :=
  ((hv ((c + s) / 2) s (by linarith [hs.1]) (by linarith [hs.1]) hs.2).sliceSmooth s
    ⟨by linarith [hs.1], le_rfl⟩).continuous

/-- **The pairing identity for `v_s dg_s`**: for a smooth compactly supported `f`,
`d/ds ∫ f d(v_s dg_s) = -∫ Δ_{g_s} f d(v_s dg_s)` on `(c, t)`. -/
theorem hasDerivAt_integral_densityMeasure [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {c d t : ℝ} (htd : t < d)
    (hg : ∀ a b (hab : a ≤ b), c ≤ a → b ≤ d →
      MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g)
    {v : ℝ → M → ℝ} (hv : ∀ a b, c < a → a ≤ b → b < t → IsConjugateHeatOn g a b v)
    (hv0 : ∀ s ∈ Ioo c t, ∀ x, 0 ≤ v s x) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hfc : HasCompactSupport f) {s : ℝ} (hs : s ∈ Ioo c t) :
    HasDerivAt (fun σ => ∫ x, f x ∂densityMeasure g v σ)
      (-∫ x, laplacian (LeviCivita (g s)) (g s) f x ∂densityMeasure g v s) s := by
  have : BorelSpace M := borelSpace_borelOf M
  have ha : c < (c + s) / 2 := by linarith [hs.1]
  have hab : (c + s) / 2 ≤ (s + t) / 2 := by linarith [hs.2]
  have h := hasDerivAt_integral_mul_of_isConjugateHeatOn_const hab
    (hg _ _ hab ha.le (by linarith [hs.2])) hf hfc (hv _ _ ha hab (by linarith [hs.2]))
    (t := s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hconv : ∀ σ ∈ Ioo c t, ∀ F : M → ℝ, ∫ x, F x ∂densityMeasure g v σ =
      ∫ x, F x * v σ x ∂riemannianVolumeMeasure I M (g σ) := fun σ hσ F =>
    integral_densityMeasure g v σ (continuous_slice_of_isConjugateHeatOn hv hσ).measurable
      (hv0 σ hσ) F
  rw [hconv s hs]
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with σ hσ using hconv σ hσ f

/-- **The ε-step of the chart variance bound.** With the data of a chart probe on a window
`(α, t)` (see `exists_chartProbe`), uniform bounds `C₀`, `C_k` for the Laplacians of the test
functions on the window, and `0 < ε < 1`:
`2 κ² A ≤ H + (2 κ² (2|A| + C₀) + 1) ε`. -/
theorem chart_eps_bound [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {c d t : ℝ} (htd : t < d)
    (hg : ∀ a b (hab : a ≤ b), c ≤ a → b ≤ d →
      MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g)
    {p : M} {v : ℝ → M → ℝ} (hv : ∀ a b, c < a → a ≤ b → b < t → IsConjugateHeatOn g a b v)
    (hv0 : ∀ s ∈ Ioo c t, ∀ x, 0 ≤ v s x)
    (hmass : ∀ s ∈ Ioo c t, densityMeasure g v s univ ≤ 1)
    (hconc : ∀ V ∈ 𝓝 p, ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[<] t,
      ENNReal.ofReal (1 - ε) ≤ densityMeasure g v s V)
    {S : Set ℝ} (hS : ∀ τ : ℝ, 0 < τ → ∃ s ∈ S, t - τ < s ∧ s < t)
    {δ : ℝ → M → M → ℝ≥0∞} {Hc : ℝ} (hH : 0 ≤ Hc)
    (hvar : ∀ s ∈ S, c < s → s < t →
      ∫⁻ a, ∫⁻ b, δ s a b ^ 2 ∂densityMeasure g v s ∂densityMeasure g v s ≤
        ENNReal.ofReal (Hc * (t - s)))
    (hδ : ∀ s ∈ S, c < s → s < t → ∀ a b (ρ : ℝ),
      (∃ K, IsCompact K ∧ riemannianBallOf (g s) a ρ ⊆ K) →
      δ s a b < ENNReal.ofReal ρ → riemannianEDistOf (g s) a b ≤ δ s a b)
    {κ A : ℝ} (hκ0 : 0 < κ) (L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) {R : ℝ}
    (hZ : ∀ z, ‖L (z - extChartAt I p p)‖ ≤ R → z ∈ (extChartAt I p).target)
    (χ : SmoothBumpFunction I p) (hχ : ∀ a ∈ tsupport χ, a ∈ (extChartAt I p).source ∧
        ‖L (extChartAt I p a - extChartAt I p p)‖ < R / 3)
    {U : Set M} (hUo : IsOpen U) (hpU : p ∈ U) (hone : ∀ a ∈ U, χ a = 1)
    {α : ℝ} (hcα : c < α) (hαt : α < t)
    (hGα : ∀ s ∈ Ioo α t, ∀ y ∈ (extChartAt I p).source,
        ‖L (extChartAt I p y - extChartAt I p p)‖ ≤ R → ∀ v : TangentSpace I y,
          κ ^ 2 * ‖L (mfderiv I 𝓘(ℝ, E) (extChartAt I p) y v)‖ ^ 2 ≤ (g s).inner y v v)
    (hlow : ∀ σ ∈ Ioo α t, ∀ x ∈ U, A <
      laplacian (LeviCivita (g σ)) (g σ) (fun a => χ a * ‖chartIsoCoord (I := I) L p a‖ ^ 2) x)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hC₀b : ∀ σ ∈ Ioo α t, ∀ x, |laplacian (LeviCivita (g σ)) (g σ)
      (fun a => χ a * ‖chartIsoCoord (I := I) L p a‖ ^ 2) x| ≤ C₀)
    {Ck : Fin (Module.finrank ℝ E) → ℝ} (hCk : ∀ k, 0 ≤ Ck k)
    (hCkb : ∀ k, ∀ σ ∈ Ioo α t, ∀ x, |laplacian (LeviCivita (g σ)) (g σ)
      (fun a => χ a * chartIsoCoord (I := I) L p a k) x| ≤ Ck k)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    2 * κ ^ 2 * A ≤ Hc + (2 * κ ^ 2 * (2 * |A| + C₀) + 1) * ε := by
  have : BorelSpace M := borelSpace_borelOf M
  set μ : ℝ → Measure M := densityMeasure g v with hμdef
  set f₀ : M → ℝ := fun a => χ a * ‖chartIsoCoord (I := I) L p a‖ ^ 2 with hf₀def
  set hk : Fin (Module.finrank ℝ E) → M → ℝ := fun k a => χ a * chartIsoCoord (I := I) L p a k
    with hkdef
  have hf₀ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₀ := contMDiff_bump_mul_normSq χ L
  have hhk : ∀ k, ContMDiff I 𝓘(ℝ, ℝ) ∞ (hk k) := fun k => contMDiff_bump_mul_coord χ L k
  have hf₀c : HasCompactSupport f₀ := χ.hasCompactSupport.mul_right
  have hhkc : ∀ k, HasCompactSupport (hk k) := fun k => χ.hasCompactSupport.mul_right
  have hct : c < t := hcα.trans hαt
  have hcd : c ≤ d := (hct.trans htd).le
  have hfin : ∀ s ∈ Ioo c t, IsFiniteMeasure (μ s) := fun s hs =>
    ⟨(hmass s hs).trans_lt ENNReal.one_lt_top⟩
  have hintg : ∀ s ∈ Ioo c t, ∀ F : M → ℝ, Continuous F → HasCompactSupport F →
      Integrable F (μ s) := by
    intro s hs F hF hFc
    have := hfin s hs
    obtain ⟨B, hB⟩ := hF.bounded_above_of_compact_support hFc
    exact Integrable.of_bound hF.measurable.aestronglyMeasurable B (ae_of_all _ hB)
  have hαc : ∀ σ ∈ Ioo α t, σ ∈ Ioo c t := fun σ hσ => ⟨hcα.trans hσ.1, hσ.2⟩
  have hαd : ∀ σ ∈ Ioo α t, σ ∈ Ioo c d := fun σ hσ => ⟨hcα.trans hσ.1, hσ.2.trans htd⟩
  have hgcd := hg c d hcd le_rfl le_rfl
  -- mass in `U` near `t`
  obtain ⟨t₃, ht₃, hmassU⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (hconc U (hUo.mem_nhds hpU) ε hε)
  set s₀ := max α t₃ with hs₀def
  have hs₀t : s₀ < t := max_lt hαt ht₃
  have hwin : ∀ σ ∈ Ioo s₀ t, σ ∈ Ioo α t ∧ σ ∈ Ioo t₃ t := fun σ hσ =>
    ⟨⟨(le_max_left _ _).trans_lt hσ.1, hσ.2⟩, ⟨(le_max_right _ _).trans_lt hσ.1, hσ.2⟩⟩
  -- derivatives of the moments
  have hd : ∀ F : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ F → HasCompactSupport F → ∀ σ ∈ Ioo s₀ t,
      HasDerivAt (fun σ => ∫ x, F x ∂μ σ)
        (-∫ x, laplacian (LeviCivita (g σ)) (g σ) F x ∂μ σ) σ := fun F hF hFc σ hσ =>
    hasDerivAt_integral_densityMeasure htd hg hv hv0 hF hFc (hαc σ (hwin σ hσ).1)
  -- lower bound for `q`
  have hq : ∀ s ∈ Ioo s₀ t, (A - (|A| + C₀) * ε) * (t - s) ≤ ∫ x, f₀ x ∂μ s := by
    intro s hs
    refine mul_sub_le_of_hasDerivAt_integral (hd f₀ hf₀ hf₀c)
      (fun σ hσ => integral_nonneg fun x => mul_nonneg χ.nonneg (sq_nonneg _))
      (fun σ hσ => hmass σ (hαc σ (hwin σ hσ).1)) hUo.measurableSet hε.le hC₀
      (fun σ hσ => hmassU (hwin σ hσ).2) (fun σ hσ x hx => (hlow σ (hwin σ hσ).1 x hx).le)
      (fun σ hσ x => (abs_le.1 (hC₀b σ (hwin σ hσ).1 x)).1) (fun σ hσ => ?_) hs
    have hσ' := (hwin σ hσ).1
    exact hintg σ (hαc σ hσ') _ (continuous_laplacian_of_metricFamilySmoothOn hcd hgcd hf₀
      (hαd σ hσ')) (hasCompactSupport_laplacian (g σ) hf₀ hf₀c)
  -- limits and bounds for the first moments
  have hlimk : ∀ k, Tendsto (fun σ => ∫ x, hk k x ∂μ σ) (𝓝[<] t) (𝓝 0) := by
    intro k
    have hμev : ∀ᶠ σ in 𝓝[<] t, μ σ univ ≤ 1 := by
      filter_upwards [Ioo_mem_nhdsLT hct] with σ hσ using hmass σ hσ
    obtain ⟨B, hB⟩ := (hhk k).continuous.bounded_above_of_compact_support (hhkc k)
    have h := tendsto_integral_of_forall_mem_nhds hμev hconc (hhk k).continuous.measurable
      (B := B) (fun x => by rw [← Real.norm_eq_abs]; exact hB x)
      (hhk k).continuous.continuousAt
    have hk0 : hk k p = 0 := by simp [hkdef, chartIsoCoord_self]
    rwa [hk0] at h
  have hm : ∀ k, ∀ s ∈ Ioo s₀ t, |∫ x, hk k x ∂μ s| ≤ Ck k * (t - s) := fun k s hs =>
    abs_le_mul_sub_of_hasDerivAt_integral (hd _ (hhk k) (hhkc k)) (hCk k)
      (fun σ hσ => hmass σ (hαc σ (hwin σ hσ).1)) (fun σ hσ x => hCkb k σ (hwin σ hσ).1 x)
      (hlimk k) hs
  -- choose a good time
  set SC := ∑ k, Ck k ^ 2 with hSCdef
  have hSC : 0 ≤ SC := Finset.sum_nonneg fun k _ => sq_nonneg _
  obtain ⟨s, hsS, hs1, hs2⟩ := hS (min (t - s₀) (ε / (2 * κ ^ 2 * SC + 1)))
    (lt_min (by linarith) (div_pos hε (by positivity)))
  have hs : s ∈ Ioo s₀ t := ⟨by linarith [min_le_left (t - s₀) (ε / (2 * κ ^ 2 * SC + 1))], hs2⟩
  have hts : 0 < t - s := by linarith [hs.2]
  have hsmall : 2 * κ ^ 2 * SC * (t - s) ≤ ε := by
    have h1 : t - s < ε / (2 * κ ^ 2 * SC + 1) := by
      linarith [min_le_right (t - s₀) (ε / (2 * κ ^ 2 * SC + 1))]
    rw [lt_div_iff₀ (by positivity)] at h1
    have e1 : (t - s) * (2 * κ ^ 2 * SC + 1) = 2 * κ ^ 2 * SC * (t - s) + (t - s) := by ring
    linarith
  obtain ⟨hsα, hs3⟩ := hwin s hs
  have hsct := hαc s hsα
  have := hfin s hsct
  -- `m₀ ≥ 1 - ε`
  have hχint : Integrable χ (μ s) := hintg s hsct _ χ.continuous χ.hasCompactSupport
  have hm₀ : 1 - ε ≤ ∫ x, χ x ∂μ s := by
    have h1 : ∫ x in U, χ x ∂μ s = (μ s).real U := by
      rw [setIntegral_congr_fun hUo.measurableSet (g := fun _ => (1 : ℝ)) hone,
        setIntegral_const, smul_eq_mul, mul_one]
    have h2 := setIntegral_le_integral (s := U) hχint (ae_of_all _ fun x => χ.nonneg)
    have h3 : 1 - ε ≤ (μ s).real U := by
      rw [measureReal_def]
      exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 (hmassU hs3)
    linarith
  -- the variance inequality from the moments
  have hvarm := sq_mul_moments_le_of_lintegral_le (μ := μ s) Finset.univ
    (w := χ) (u := fun k a => chartIsoCoord (I := I) L p a k) (fun a => χ.nonneg) hχint
    (fun k _ => hintg s hsct _ (hhk k).continuous (hhkc k))
    (fun k _ => hintg s hsct _ (contMDiff_bump_mul_coord_sq χ L k).continuous
      χ.hasCompactSupport.mul_right)
    (ofReal_bump_sum_sq_le (g s) p L hκ0 hZ (hGα s hsα) (hδ s hsS hsct.1 hsct.2) χ hχ)
    (hvar s hsS hsct.1 hsct.2) (mul_nonneg hH hts.le)
  have hqconv : ∫ a, χ a * ∑ k, chartIsoCoord (I := I) L p a k ^ 2 ∂μ s = ∫ x, f₀ x ∂μ s := by
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    simp only [hf₀def, EuclideanSpace.real_norm_sq_eq]
  rw [hqconv] at hvarm
  have hmsq : ∑ k, (∫ a, χ a * chartIsoCoord (I := I) L p a k ∂μ s) ^ 2 ≤ SC * (t - s) ^ 2 := by
    rw [hSCdef, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    have h := hm k s hs
    calc (∫ a, χ a * chartIsoCoord (I := I) L p a k ∂μ s) ^ 2
        = |∫ x, hk k x ∂μ s| ^ 2 := (sq_abs _).symm
      _ ≤ (Ck k * (t - s)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      _ = Ck k ^ 2 * (t - s) ^ 2 := by ring
  have hq0 : 0 ≤ ∫ x, f₀ x ∂μ s := integral_nonneg fun x => mul_nonneg χ.nonneg (sq_nonneg _)
  exact final_algebra hC₀ hε hε1 hts hm₀ hq0 (hq s hs) hmsq (by linarith [hvarm]) hsmall

/-- **The chart variance bound** (the analytic core of journal Proposition 9.18). See the module
docstring for the hypotheses. The conclusion is `4 dim M ≤ H`. -/
theorem four_mul_finrank_le_of_chart_variance [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    {g : ℝ → SmoothRiemannianMetric I M} {c d t : ℝ} (hct : c < t) (htd : t < d)
    (hg : ∀ a b (hab : a ≤ b), c ≤ a → b ≤ d →
      MetricFamilySmoothOn (RealTimeInterval.closed a b hab) g)
    {p : M} {v : ℝ → M → ℝ} (hv : ∀ a b, c < a → a ≤ b → b < t → IsConjugateHeatOn g a b v)
    (hv0 : ∀ s ∈ Ioo c t, ∀ x, 0 ≤ v s x)
    (hmass : ∀ s ∈ Ioo c t, densityMeasure g v s univ ≤ 1)
    (hconc : ∀ V ∈ 𝓝 p, ∀ ε : ℝ, 0 < ε → ∀ᶠ s in 𝓝[<] t,
      ENNReal.ofReal (1 - ε) ≤ densityMeasure g v s V)
    {S : Set ℝ} (hS : ∀ τ : ℝ, 0 < τ → ∃ s ∈ S, t - τ < s ∧ s < t)
    {δ : ℝ → M → M → ℝ≥0∞} {Hc : ℝ} (hH : 0 ≤ Hc)
    (hvar : ∀ s ∈ S, c < s → s < t →
      ∫⁻ a, ∫⁻ b, δ s a b ^ 2 ∂densityMeasure g v s ∂densityMeasure g v s ≤
        ENNReal.ofReal (Hc * (t - s)))
    (hδ : ∀ s ∈ S, c < s → s < t → ∀ a b (ρ : ℝ),
      (∃ K, IsCompact K ∧ riemannianBallOf (g s) a ρ ⊆ K) →
      δ s a b < ENNReal.ofReal ρ → riemannianEDistOf (g s) a b ≤ δ s a b) :
    (4 * Module.finrank ℝ E : ℝ) ≤ Hc := by
  have hcd : c ≤ d := (hct.trans htd).le
  have hgcd := hg c d hcd le_rfl le_rfl
  refine le_of_forall_sq_mul fun κ hκ0 hκ1 δ' hδ' => ?_
  obtain ⟨L, R, τ₁, χ, U, τ₂, hR, hτ₁, hZ, hG, hχ, hUo, hpU, hone, hτ₂, hlow⟩ :=
    exists_chartProbe hcd hgcd hct htd p hκ0 hκ1 hδ'
  set α := max ((c + t) / 2) (t - min τ₁ τ₂ / 2) with hαdef
  have hcα : c < α := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hαt : α < t := max_lt (by linarith) (by linarith [lt_min hτ₁ hτ₂])
  have hβd : (t + d) / 2 < d := by linarith
  have hwin : ∀ σ ∈ Ioo α t, σ ∈ Ioo (t - τ₁) (t + τ₁) ∧ σ ∈ Ioo (t - τ₂) (t + τ₂) := by
    intro σ hσ
    have h1 : t - min τ₁ τ₂ / 2 < σ := lt_of_le_of_lt (le_max_right _ _) hσ.1
    exact ⟨⟨by linarith [min_le_left τ₁ τ₂], by linarith [hσ.2]⟩,
      ⟨by linarith [min_le_right τ₁ τ₂], by linarith [hσ.2]⟩⟩
  have hIcc : ∀ σ ∈ Ioo α t, σ ∈ Icc α ((t + d) / 2) := fun σ hσ =>
    ⟨hσ.1.le, by linarith [hσ.2]⟩
  obtain ⟨C₀, hC₀, hC₀b⟩ := exists_abs_laplacian_le hcd hgcd (contMDiff_bump_mul_normSq χ L)
    χ.hasCompactSupport.mul_right hcα hβd
  choose Ck hCk hCkb using fun k => exists_abs_laplacian_le hcd hgcd
    (contMDiff_bump_mul_coord χ L k) χ.hasCompactSupport.mul_right hcα hβd
  have hb : 0 ≤ 2 * κ ^ 2 * (2 * |2 * (Module.finrank ℝ E : ℝ) - δ'| + C₀) + 1 := by positivity
  have h := le_of_forall_le_add_mul hb fun ε hε hε1 =>
    chart_eps_bound htd hg hv hv0 hmass hconc hS hH hvar hδ hκ0 L hZ χ hχ hUo hpU hone hcα hαt
      (fun s hs => hG s (hwin s hs).1) (fun σ hσ => hlow σ (hwin σ hσ).2) hC₀
      (fun σ hσ => hC₀b σ (hIcc σ hσ)) hCk (fun k σ hσ => hCkb k σ (hIcc σ hσ)) hε hε1
  have e : κ ^ 2 * (4 * (Module.finrank ℝ E : ℝ) - 2 * δ') =
      2 * κ ^ 2 * (2 * (Module.finrank ℝ E : ℝ) - δ') := by ring
  rw [e]
  exact h

end Core

end RicciFlow.Analysis.Heat.BlowUp

end
