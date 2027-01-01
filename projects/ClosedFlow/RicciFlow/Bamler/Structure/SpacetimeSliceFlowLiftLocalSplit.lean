/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SpacetimeSliceFlowLiftSplit
import RicciFlow.Geometry.Curvature.Bounds.RicciNorm
import RicciFlow.Geometry.Curvature.Metric.NormConversion
import DifferentialGeometry.Geometry.Metric.Family.Comparison

/-! # (d1-loc) over a one-hop lift and the one-chart metric distortion

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Cl_rrm_conv_pt` (a), l.4802–4804
("bounded distortion of distances"). The node (d1-loc) `SpacetimeSliceFlowLiftLocalStatement`
(`SpacetimeSliceFlowLiftSplit.lean`) is reduced to one spacetime child and one proved generic
estimate:

* (d1-loc-hop) `SpacetimeSliceChartHopLiftStatement`: one *hop* of a slice chain, that is two
  points of one chart slice at time `t` at one-chart distance `< δ`, lifts back to time `t(z)`
  with distance factor `κ`, from any base point of `B(z, ρ)`;
* (ii) `IsRicciFlowOn.inner_le_exp_of_curvDerivNorm_le` (PROVED, generic): along a smooth Ricci
  flow `∂_t g = -2 Ric` with `|Rm| ≤ K` on the worldline segment of `x`,
  `g_s(v, v) ≤ exp(2 n K |s - s₀|) g_{s₀}(v, v)`. It is the distortion step of (d1-loc-hop).

The glue `spacetimeSliceFlowLiftLocal_of_hop` is an induction over the chain: `d_t(y(t), x) < R`
gives a chain `y(t) = z₀, …, z_k = x` with `Σ d_i < R ≤ δ`; every hop is `< δ`, so it lifts with
factor `κ`, and the lifted base points stay in `B(z, ρ₀ + κ Σ_{j ≤ i} d_j) ⊆ B(z, ρ)`.

Main results:
* `RicciFlow.Geometry.IsRicciFlowOn.inner_le_exp_of_curvDerivNorm_le` : (ii);
* `spacetimeSliceFlowLiftLocal_of_hop` : (d1-loc) ⇐ (d1-loc-hop);
* `nashRowLimitCurvatureRadiusFloor'_of_sliceLiftHopSplit_children` :
  B1-iii ⇐ (ii-a) + (d1-loc-hop) + (d1-mid) + (B-iii).

Not used: `NashRowStarCoverStatement'`, B / B1 / B1-ii, `Lem_tdrrm` (g), constants of
`Box216BridgeTransport`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open DifferentialGeometry RicciFlow.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open scoped Topology Manifold ContDiff

namespace RicciFlow.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **(ii) One-chart metric distortion along a Ricci flow.** If `(g_r)` is a smooth Ricci flow on
a set of times containing the segment between `s₀` and `s`, and `|Rm_{g_r}|(x) ≤ K` for every `r`
of that segment, then `g_s(v, v) ≤ exp(2 n K |s - s₀|) g_{s₀}(v, v)`, `n = dim M`.

*Proof.* `∂_r g_r(v, v) = -2 Ric_{g_r}(v, v)` and `|Ric(v, v)| ≤ (n - 1) |Rm| g(v, v)`
(`abs_ricciTensor_le_pred_mul_rmNorm`), then Grönwall
(`inner_le_exp_mul_inner_of_abs_deriv_le`). -/
theorem IsRicciFlowOn.inner_le_exp_of_curvDerivNorm_le {g : ℝ → SmoothRiemannianMetric I M}
    {T : Set ℝ} (hg : IsRicciFlowOn g T) {K s₀ s : ℝ} {x : M} (hT : uIcc s₀ s ⊆ T)
    (hRm : ∀ r ∈ uIcc s₀ s, curvDerivNorm 0 (g r) x ≤ K) (v : TangentSpace I x) :
    (g s).inner x v v ≤
      Real.exp (2 * (Module.finrank ℝ E : ℝ) * K * |s - s₀|) * (g s₀).inner x v v := by
  refine inner_le_exp_mul_inner_of_abs_deriv_le g x v (a := s₀ ⊓ s) (b := s₀ ⊔ s) ?_
    right_mem_uIcc left_mem_uIcc
  intro r hr
  have hv : 0 ≤ (g r).inner x v v := by
    by_cases hv : v = 0
    · simp [hv]
    · exact ((g r).pos x v hv).le
  have hc := RicciFlow.Geometry.Curvature.abs_ricciTensor_le_pred_mul_rmNorm (g r) x v
  rw [← RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq] at hc
  have hcK : curvDerivNorm 0 (g r) x ≤ K := hRm r hr
  have hc0 : 0 ≤ curvDerivNorm 0 (g r) x := by
    rw [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq]
    exact Real.sqrt_nonneg _
  have hn : (0 : ℝ) ≤ Module.finrank ℝ E := Nat.cast_nonneg _
  refine ⟨_, (hg.equation r (hT hr) x v v).mono hT, ?_⟩
  rw [abs_mul, abs_neg, abs_two]
  nlinarith [mul_nonneg (mul_nonneg hn (sub_nonneg.2 hcK)) hv, mul_nonneg hc0 hv]

end RicciFlow.Geometry

open scoped NNReal ENNReal

universe u uE
namespace RicciFlow.Bamler.Structure

/-- **(d1-loc-hop) One hop of a slice chain lifts back along the flow.** Let `𝓢` be a Ricci flow
spacetime, `z ∈ 𝓜`, `s' > 0`, with `P(z; s')` unscathed and `sup_{P(z; s')} |Rm| ≤ s'⁻²`. For
`ρ < s'` and `κ > 1` there are `τ > 0` and `δ > 0` such that for every `t ∈ I` with
`|t - t(z)| ≤ τ`, every `w ∈ B(z, ρ)` and every `x` with one-chart distance
`d^{ch}_t(w(t), x) < δ` (`chartSliceEDist`), `x = v(t)` for some `v` in the slice of `z` with
`d_{t(z)}(w, v) ≤ κ · d^{ch}_t(w(t), x)`.

*Source.* Bamler III `Cl_rrm_conv_pt` (a), l.4802–4804; journal Definitions 9.2, 9.3, 9.6.

*Why true.* Fix `ρ < ρ' < s'` and `λ ∈ (1, κ)`. `K = cl B(z, ρ)` (closure in the slice) is
compact (closed in the compact `cl B(z, s')`, unscathed) and lies in `{d_{t(z)}(z, ·) ≤ ρ}`
(`d_{t(z)}(z, ·)` is upper semicontinuous: a chart gives `d(p, p') → 0` as `p' → p`). (i) Every
`p ∈ K` has a flow box `Φ_p(U_p × J_p)` (`exists_flowBoxRep_chart`) with `Φ_p(U_p × {t(z)})`
inside `B(z, ρ')`; by compactness finitely many half-size boxes cover `K`, with a common time
window `J ∋ t(z)`, and on the boxes `g'_{Φ,t}` is uniformly equivalent to a Euclidean metric, so
a `g'_t`-path of length `< 2δ` from a point of a half-size box stays in its full box (`δ` a
Lebesgue number, uniform in `t ∈ J`). (ii) The worldline of `Φ_p(a, t(z)) ∈ B(z, s')` stays in
`P(z; s')` for `|t - t(z)| ≤ s'²`, so `|Rm| ≤ s'⁻²` on it and
`IsRicciFlowOn.inner_le_exp_of_curvDerivNorm_le` gives `g'_{t(z)} ≤ λ² g'_t` for
`exp(2 n τ / s'²) ≤ λ²`. (iii) A chart path of `g'_t`-length `< d^{ch} + ε < δ` from `w(t)` to
`x` lies in one box (compatibility makes the chart transitions `g'_t`-isometries), so its pull
back to time `t(z)` in that box has `g'_{t(z)}`-length `≤ λ (d^{ch} + ε)` and ends at `v` with
`v(t) = x`; `d_{t(z)}(w, v) ≤ λ (d^{ch} + ε)` for every `ε > 0` (`v` is unique,
`SurvivesTo.unique`).

*Size.* 220–320 lines: (i) uniform half-size flow boxes over `K` (80–120, compactness and
`exists_flowBoxRep_chart`, `continuousOn_survivalPoint_prod`); (iii) the box-containment of short
chart paths and their pull back (100–150); (ii) is `IsRicciFlowOn.inner_le_exp_of_curvDerivNorm_le`
(proved here) plus the worldline-in-`P(z; s')` step (20–40). -/
def SpacetimeSliceChartHopLiftStatement : Prop :=
  ∀ {I : Set ℝ} {𝓜 : Type u} [TopologicalSpace 𝓜] (𝓢 : RicciFlowSpacetime I 𝓜) (z : 𝓜)
    (s' : ℝ), 0 < s' → 𝓢.IsUnscathed z s' (s' ^ 2) (s' ^ 2) →
    𝓢.RmBoundedOn (𝓢.parabolicBall z s') (s' ^ 2)⁻¹ →
    ∀ ρ : ℝ, ρ < s' → ∀ κ : ℝ, 1 < κ → ∃ τ : ℝ, 0 < τ ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ I, |t - 𝓢.time z| ≤ τ → ∀ w ∈ 𝓢.sliceBall z ρ, ∀ x : 𝓜,
        𝓢.chartSliceEDist t (𝓢.survivalPoint w t) x < ENNReal.ofReal δ →
        ∃ v, 𝓢.time v = 𝓢.time z ∧ t ∈ 𝓢.survivalTimes v ∧ 𝓢.survivalPoint v t = x ∧
          𝓢.sliceEDist (𝓢.time z) w v ≤
            ENNReal.ofReal κ * 𝓢.chartSliceEDist t (𝓢.survivalPoint w t) x

/-- **(d1-loc) ⇐ (d1-loc-hop).** With `τ, δ` from (d1-loc-hop) (and `τ ≤ s'²`, so that `y`
survives until `t`), `d_t(y(t), x) < R` gives a chain from `y(t)` to `x` of length `< R ≤ δ`. By
induction on the chain, each hop (of length `< δ`) lifts with factor `κ` from the lift of its
first point, which stays in `B(z, ρ₀ + κ · (partial length)) ⊆ B(z, ρ)`. -/
theorem spacetimeSliceFlowLiftLocal_of_hop (hhop : SpacetimeSliceChartHopLiftStatement.{u}) :
    SpacetimeSliceFlowLiftLocalStatement.{u} := by
  intro I 𝓜 _ 𝓢 z s' hs' hU hRm ρ hρ κ hκ
  obtain ⟨τ, hτ, δ, hδ, hstep⟩ := hhop 𝓢 z s' hs' hU hRm ρ hρ κ hκ
  refine ⟨min τ (s' ^ 2), lt_min hτ (by positivity), δ, hδ,
    fun t ht htz ρ₀ R hR hRδ hρ₀ y hy x hx => ?_⟩
  have htτ : |t - 𝓢.time z| ≤ τ := htz.trans (min_le_left _ _)
  have hts : |t - 𝓢.time z| ≤ s' ^ 2 := htz.trans (min_le_right _ _)
  have hκ0 : 0 < κ := zero_lt_one.trans hκ
  -- one hop, from a base point `w ∈ B(z, c)`
  have hop1 : ∀ (w p : 𝓜) (c r : ℝ), w ∈ 𝓢.sliceBall z c → c + κ * r ≤ ρ → r ≤ δ →
      𝓢.chartSliceEDist t (𝓢.survivalPoint w t) p < ENNReal.ofReal r →
      ∃ v ∈ 𝓢.sliceBall z (c + κ * r), t ∈ 𝓢.survivalTimes v ∧ 𝓢.survivalPoint v t = p := by
    intro w p c r hw hcr hrδ hD
    have hc : 0 < c := ENNReal.ofReal_pos.1 (zero_le.trans_lt hw.2)
    have hr : 0 < r := ENNReal.ofReal_pos.1 (zero_le.trans_lt hD)
    have hκr : 0 < κ * r := mul_pos hκ0 hr
    have hwρ : w ∈ 𝓢.sliceBall z ρ :=
      ⟨hw.1, hw.2.trans_le (ENNReal.ofReal_le_ofReal (by linarith))⟩
    obtain ⟨v, hvz, hvt, hvp, hwv⟩ :=
      hstep t ht htτ w hwρ p (hD.trans_le (ENNReal.ofReal_le_ofReal hrδ))
    refine ⟨v, ⟨hvz, ?_⟩, hvt, hvp⟩
    have hlt : ENNReal.ofReal κ * 𝓢.chartSliceEDist t (𝓢.survivalPoint w t) p <
        ENNReal.ofReal (κ * r) := by
      rw [ENNReal.ofReal_mul hκ0.le]
      exact ENNReal.mul_lt_mul_right (by simpa using hκ0) ENNReal.ofReal_ne_top hD
    calc 𝓢.sliceEDist (𝓢.time z) z v
        ≤ 𝓢.sliceEDist (𝓢.time z) z w + 𝓢.sliceEDist (𝓢.time z) w v :=
          𝓢.sliceEDist_triangle _ _ _ _
      _ < ENNReal.ofReal c + ENNReal.ofReal (κ * r) :=
          ENNReal.add_lt_add hw.2 (hwv.trans_lt hlt)
      _ = ENNReal.ofReal (c + κ * r) := (ENNReal.ofReal_add hc.le hκr.le).symm
  -- induction over the chain
  have key : ∀ l : List 𝓜, ∀ (w : 𝓜) (c r : ℝ), w ∈ 𝓢.sliceBall z c → c + κ * r ≤ ρ →
      r ≤ δ → 𝓢.chainEDist t (𝓢.survivalPoint w t) l x < ENNReal.ofReal r →
      ∃ v ∈ 𝓢.sliceBall z (c + κ * r), t ∈ 𝓢.survivalTimes v ∧ 𝓢.survivalPoint v t = x := by
    intro l
    induction l with
    | nil =>
      intro w c r hw hcr hrδ hD
      simp only [RicciFlowSpacetime.chainEDist] at hD
      exact hop1 w x c r hw hcr hrδ hD
    | cons q l ih =>
      intro w c r hw hcr hrδ hD
      simp only [RicciFlowSpacetime.chainEDist] at hD
      set A := 𝓢.chartSliceEDist t (𝓢.survivalPoint w t) q with hA
      set B := 𝓢.chainEDist t q l x with hB
      have hAB : A + B ≠ ⊤ := hD.ne_top
      have hAt : A ≠ ⊤ := (ENNReal.add_ne_top.1 hAB).1
      have hBt : B ≠ ⊤ := (ENNReal.add_ne_top.1 hAB).2
      have hsum : A.toReal + B.toReal < r := by
        rw [← ENNReal.toReal_add hAt hBt]
        exact (ENNReal.lt_ofReal_iff_toReal_lt hAB).1 hD
      have hAnn : 0 ≤ A.toReal := ENNReal.toReal_nonneg
      have hBnn : 0 ≤ B.toReal := ENNReal.toReal_nonneg
      set e := (r - A.toReal - B.toReal) / 2 with he
      have he0 : 0 < e := by rw [he]; linarith
      have hA' : A < ENNReal.ofReal (A.toReal + e) :=
        (ENNReal.lt_ofReal_iff_toReal_lt hAt).2 (by linarith)
      have hB' : B < ENNReal.ofReal (r - (A.toReal + e)) :=
        (ENNReal.lt_ofReal_iff_toReal_lt hBt).2 (by rw [he]; linarith)
      have hκ' : κ * (A.toReal + e) ≤ κ * r :=
        mul_le_mul_of_nonneg_left (by rw [he]; linarith) hκ0.le
      obtain ⟨v₁, hv₁, -, hv₁q⟩ :=
        hop1 w q c (A.toReal + e) hw (by linarith) (by rw [he]; linarith) hA'
      have hcr' : c + κ * (A.toReal + e) + κ * (r - (A.toReal + e)) = c + κ * r := by ring
      obtain ⟨v, hv, hvt, hvx⟩ :=
        ih v₁ (c + κ * (A.toReal + e)) (r - (A.toReal + e)) hv₁ (by rw [hcr']; exact hcr)
          (by rw [he]; linarith) (by rw [hv₁q]; exact hB')
      rw [hcr'] at hv
      exact ⟨v, hv, hvt, hvx⟩
  -- `y` survives until `t`, and `d_t(y(t), x) < R` is realised by a chain
  have hκR : 0 < κ * R := mul_pos hκ0 hR
  have hys : y ∈ 𝓢.sliceBall z s' :=
    ⟨hy.1, hy.2.trans_le (ENNReal.ofReal_le_ofReal (by linarith))⟩
  have hyt : t ∈ 𝓢.survivalTimes y :=
    hU.2 y hys ⟨⟨by linarith [(abs_le.1 hts).1], by linarith [(abs_le.1 hts).2]⟩, ht⟩
  obtain ⟨-, hxd⟩ := hx
  rw [𝓢.time_survivalPoint hyt] at hxd
  obtain ⟨l, hl⟩ := iInf_lt_iff.1 hxd
  exact key l y ρ₀ R hy hρ₀ hRδ hl

/-- **(d1) ⇐ (d1-loc-hop) + (d1-mid)**. -/
theorem spacetimeSliceFlowLift_of_hop_children (hhop : SpacetimeSliceChartHopLiftStatement.{u})
    (hmid : SliceEDistApproxMidpointStatement.{u}) : SpacetimeSliceFlowLiftStatement.{u} :=
  spacetimeSliceFlowLift_of_children (spacetimeSliceFlowLiftLocal_of_hop hhop) hmid

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]

/-- **B1-iii over (ii-a), (d1-loc-hop), (d1-mid), (B-iii)**. -/
theorem nashRowLimitCurvatureRadiusFloor'_of_sliceLiftHopSplit_children
    (hA : RegularStarBoxSliceLiftNearStatement.{u})
    (hhop : SpacetimeSliceChartHopLiftStatement.{u})
    (hmid : SliceEDistApproxMidpointStatement.{u})
    (hBiii : RegularStarBoxChainStatement.{u}) :
    NashRowLimitCurvatureRadiusFloorStatement'.{u} E :=
  nashRowLimitCurvatureRadiusFloor'_of_sliceLiftSplit_children hA
    (spacetimeSliceFlowLiftLocal_of_hop hhop) hmid hBiii

end RicciFlow.Bamler.Structure
