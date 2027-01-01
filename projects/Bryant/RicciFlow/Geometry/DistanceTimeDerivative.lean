/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Distance.LengthVariation
import DifferentialGeometry.Geometry.Metric.Family.TimeDerivative
import DifferentialGeometry.Geometry.Comparison.Distance.Calabi
import RicciFlow.Geometry.SuperRicciFlowBochner
import RicciFlow.Geometry.DistanceSecondVariation

/-!
# The time derivative of the distance along a super Ricci flow

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 3.36(B)
(`H_n`-concentration), evolving case. Its source [7, Theorem 3.5] combines the second variation
of length with the time derivative of the distance: for a minimizing `g_{t₀}`-geodesic `σ`
of length `d` from `x` to `y`, `d_t(x, y) ≤ L_t(σ)` and, along a super Ricci flow
`∂_t g ≥ -2 Ric`,
`∂_t L_t(σ)|_{t₀} = ∫₀^d ½ ∂_t g(σ', σ') ≥ -∫₀^d Ric(σ', σ')`.

- `hasDerivAt_arcLength_of_metricFamilySmoothOn`: for a smooth family of metrics
  (DifferentialGeometry's `MetricFamilySmoothOn`) and a `C¹` curve with nonvanishing velocity,
  `t ↦ L_t(γ)` is differentiable at regular times with derivative
  `∫ ∂_t g(γ', γ') / (2 |γ'|_{g_t})`;
- `neg_integral_ricci_le_arcLength_deriv`: along a super Ricci flow, for a `g_t`-unit-speed
  curve this derivative is at least `-∫ Ric_{g_t}(γ', γ')`;
- `eventually_sq_riemannianEDistOf_le`: hence, for a unit-speed `g_{t₀}`-curve `σ` of length
  `d`, for every `ε > 0` and all `t < t₀` close to `t₀`,
  `d_t(σ(0), σ(d))² ≤ d² + (t₀ - t) (2d ∫₀^d Ric_{g_{t₀}}(σ', σ') + ε)`.
  This is the backward-in-time (barrier) form of `∂_t d² ≥ -2d ∫ Ric(σ', σ')` used at a
  first touching time.

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `hasDerivAt_arcLength_of_metricFamilySmoothOn` from
`pathLength_timeDeriv_of_ricciFlow` in
`Geometry/Flow/RicciFlow/Estimates/Distance/LengthVariation.lean`. Changes: a smooth family of
metrics with time derivative `∂ₜg` in place of a Ricci flow, where `∂ₜg = -2 Ric`.
-/

open Set Filter Function Bundle Manifold MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Variation
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace RicciFlow.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

omit [I.Boundaryless] [T2Space M] in
/-- **Time derivative of the length of a fixed curve under a smooth family of metrics.** At a
regular time `t`, for a `C¹` curve `γ` with nonvanishing velocity on `[a, b]`,
`d/dt L_t(γ|[a,b]) = ∫ₐᵇ ∂_t g(γ', γ') / (2 |γ'|_{g_t})` (and the integrand is integrable). -/
theorem hasDerivAt_arcLength_of_metricFamilySmoothOn {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn (I := I) (M := M) D g)
    {t : ℝ} (ht : t ∈ D.regular) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) {a b : ℝ}
    (hab : a ≤ b) (hvel : ∀ u ∈ Icc a b, curveVelocity (I := I) γ u ≠ 0) :
    IntervalIntegrable (fun u => deriv (fun s => (g s).inner (γ u)) t
        (curveVelocity (I := I) γ u) (curveVelocity (I := I) γ u) /
      (2 * Real.sqrt ((g t).inner (γ u) (curveVelocity (I := I) γ u)
        (curveVelocity (I := I) γ u)))) MeasureTheory.volume a b ∧
    HasDerivAt (fun s => arcLength (I := I) (g s) γ a b)
      (∫ u in a..b, deriv (fun s => (g s).inner (γ u)) t (curveVelocity (I := I) γ u)
          (curveVelocity (I := I) γ u) /
        (2 * Real.sqrt ((g t).inner (γ u) (curveVelocity (I := I) γ u)
          (curveVelocity (I := I) γ u)))) t := by
  classical
  let v : (u : ℝ) → TangentSpace I (γ u) := fun u => curveVelocity (I := I) γ u
  let G : ℝ → ℝ → ℝ := fun s u => (g s).inner (γ u) (v u) (v u)
  let G' : ℝ → ℝ → ℝ := fun s u => deriv (fun r => (g r).inner (γ u)) s (v u) (v u)
  let F : ℝ → ℝ → ℝ := fun s u => Real.sqrt (G s u)
  let F' : ℝ → ℝ → ℝ := fun s u => G' s u / (2 * Real.sqrt (G s u))
  obtain ⟨α, β, htIoo, hwin⟩ := D.exists_Icc_regular ht
  let Kset : Set (ℝ × ℝ) := Icc α β ×ˢ Icc a b
  have hvLift : Continuous (fun u : ℝ =>
      TotalSpace.mk' E (E := fun y : M => TangentSpace I y) (γ u) (v u)) := by
    have h := MFDerivAlongCurve.continuous_tangentMap_unitLift (I := I) (M := M) (γ := γ)
      (by norm_num) hγ
    simpa only [v, curveVelocity, tangentMap] using h
  have htime : Continuous (fun q : ↥Kset => ((q : ℝ × ℝ).1)) :=
    continuous_fst.comp continuous_subtype_val
  have hparam : Continuous (fun q : ↥Kset => ((q : ℝ × ℝ).2)) :=
    continuous_snd.comp continuous_subtype_val
  have hbase : Continuous (fun q : ↥Kset => γ ((q : ℝ × ℝ).2)) := hγ.continuous.comp hparam
  have hvec : ∀ _i : Fin 2, Continuous (fun q : ↥Kset =>
      TotalSpace.mk' E (E := fun y : M => TangentSpace I y) (γ ((q : ℝ × ℝ).2))
        (v ((q : ℝ × ℝ).2))) := fun _i => hvLift.comp hparam
  have hGcontOn : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2) Kset := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heval := hg.metricTensor_cont.eval_continuous (P := ↥Kset)
      (τ := fun q => ((q : ℝ × ℝ).1)) (b := fun q => γ ((q : ℝ × ℝ).2)) htime
      (fun q => D.regular_subset (hwin q.2.1)) hbase (v := fun _i q => v ((q : ℝ × ℝ).2)) hvec
    refine heval.congr (fun q => ?_)
    rw [Tensor0SBundle.metricTensorField_apply]
    rfl
  have hG'contOn : ContinuousOn (fun p : ℝ × ℝ => G' p.1 p.2) Kset := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hsec : Continuous (fun q : ↥Kset =>
        TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
          (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          (γ ((q : ℝ × ℝ).2)) (deriv (fun r => (g r).inner (γ ((q : ℝ × ℝ).2)))
            ((q : ℝ × ℝ).1))) := by
      have hc := hg.contMDiffOn_inner_time_deriv.continuousOn
      exact hc.comp_continuous (htime.prodMk hbase) fun q => ⟨hwin q.2.1, mem_univ _⟩
    have hScalar : Continuous (fun q : ↥Kset => TotalSpace.mk' ℝ (E := fun _ : M => ℝ)
        (γ ((q : ℝ × ℝ).2)) (G' (q : ℝ × ℝ).1 (q : ℝ × ℝ).2)) :=
      Continuous.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ)
        (b := fun q : ↥Kset => γ ((q : ℝ × ℝ).2)) hsec (hvec 0) (hvec 1)
    exact (continuous_snd.comp (Trivial.homeomorphProd M ℝ).continuous).comp hScalar
  have hpos : ∀ p ∈ Kset, 0 < G p.1 p.2 := fun p hp =>
    (g p.1).pos (γ p.2) (v p.2) (hvel p.2 hp.2)
  have hFcontOn : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) Kset :=
    Real.continuous_sqrt.comp_continuousOn hGcontOn
  have hF'contOn : ContinuousOn (fun p : ℝ × ℝ => F' p.1 p.2) Kset := by
    apply ContinuousOn.div hG'contOn
      (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hGcontOn))
    intro p hp
    exact ne_of_gt (mul_pos two_pos (Real.sqrt_pos.2 (hpos p hp)))
  have hFslice : ∀ s ∈ Icc α β, ContinuousOn (F s) (Icc a b) := by
    intro s hs
    have hcomp := hFcontOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun u hu => ⟨hs, hu⟩)
    with_unfolding_all exact hcomp
  have hF'slice : ∀ s ∈ Icc α β, ContinuousOn (F' s) (Icc a b) := by
    intro s hs
    have hcomp := hF'contOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun u hu => ⟨hs, hu⟩)
    with_unfolding_all exact hcomp
  have hpoint : ∀ s ∈ Ioo α β, ∀ u ∈ Icc a b, HasDerivAt (fun r => F r u) (F' s u) s := by
    intro s hs u hu
    have hsreg : s ∈ D.regular := hwin ⟨hs.1.le, hs.2.le⟩
    have hmetric := hg.hasDerivAt_inner hsreg (γ u) (v u) (v u)
    exact hmetric.sqrt (hpos (s, u) ⟨⟨hs.1.le, hs.2.le⟩, hu⟩).ne'
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'contOn
  have hkey := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume) (a := a) (b := b) (F := F) (F' := F') (x₀ := t)
    (bound := fun _ => C) (s := Ioo α β) (Ioo_mem_nhds htIoo.1 htIoo.2)
    (Filter.eventually_of_mem (Ioo_mem_nhds htIoo.1 htIoo.2) fun s hs => by
      rw [uIoc_of_le hab]
      exact ((hFslice s ⟨hs.1.le, hs.2.le⟩).mono Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc)
    ((hFslice t ⟨htIoo.1.le, htIoo.2.le⟩).intervalIntegrable_of_Icc hab)
    (by
      rw [uIoc_of_le hab]
      exact ((hF'slice t ⟨htIoo.1.le, htIoo.2.le⟩).mono Ioc_subset_Icc_self).aestronglyMeasurable
        measurableSet_Ioc)
    (Filter.Eventually.of_forall fun u hu s hs => by
      rw [uIoc_of_le hab] at hu
      exact hC (s, u) ⟨⟨hs.1.le, hs.2.le⟩, ⟨hu.1.le, hu.2⟩⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun u hu s hs => by
      rw [uIoc_of_le hab] at hu
      exact hpoint s hs u ⟨hu.1.le, hu.2⟩)
  exact ⟨((hF'slice t ⟨htIoo.1.le, htIoo.2.le⟩).intervalIntegrable_of_Icc hab), hkey.2⟩

/-- **Super Ricci flows shrink unit-speed curves at most at the Ricci rate.** Along a smooth
super Ricci flow (`∂_t g ≥ -2 Ric` near the regular time `t`), the derivative of the length of a
`g_t`-unit-speed curve satisfies `-∫ₐᵇ Ric_{g_t}(γ', γ') ≤ ∫ₐᵇ ∂_t g(γ', γ') / (2 |γ'|_{g_t})`. -/
theorem neg_integral_ricci_le_arcLength_deriv {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn (I := I) (M := M) D g)
    {J : Set ℝ} (hsrf : IsSuperRicciFlowOn g J) {t : ℝ} (ht : t ∈ D.regular) (hJ : J ∈ 𝓝 t)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I 1 γ) {a b : ℝ} (hab : a ≤ b)
    (hunit : ∀ u, (g t).inner (γ u) (curveVelocity (I := I) γ u)
      (curveVelocity (I := I) γ u) = 1) :
    -(∫ u in a..b, ricciTensor (I := I) (g t) (γ u) (curveVelocity (I := I) γ u)
        (curveVelocity (I := I) γ u)) ≤
      ∫ u in a..b, deriv (fun s => (g s).inner (γ u)) t (curveVelocity (I := I) γ u)
          (curveVelocity (I := I) γ u) /
        (2 * Real.sqrt ((g t).inner (γ u) (curveVelocity (I := I) γ u)
          (curveVelocity (I := I) γ u))) := by
  have hvel : ∀ u ∈ Icc a b, curveVelocity (I := I) γ u ≠ 0 := fun u _ hv => by
    have h := hunit u
    rw [hv, map_zero] at h
    exact zero_ne_one h
  have hint := (hasDerivAt_arcLength_of_metricFamilySmoothOn hg ht hγ hab hvel).1
  have hRic : IntervalIntegrable (fun u => ricciTensor (I := I) (g t) (γ u)
      (curveVelocity (I := I) γ u) (curveVelocity (I := I) γ u)) MeasureTheory.volume a b :=
    (continuous_ricciTensor_curveVelocity (g t) hγ).intervalIntegrable a b
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_mono_on hab hRic.neg hint fun u _ => ?_
  rw [hunit u, Real.sqrt_one, mul_one]
  have hq := hg.hasDerivAt_inner ht (γ u) (curveVelocity (I := I) γ u)
    (curveVelocity (I := I) γ u)
  have h := hsrf.neg_two_ricci_le_of_hasDerivAt hJ (γ u) (curveVelocity (I := I) γ u) hq
  linarith

/-- **Backward-in-time bound for the squared distance along a super Ricci flow.** Let `σ` be a
`g_{t₀}`-unit-speed `C¹` curve, `d ≥ 0`, and let the family be smooth with `∂_t g ≥ -2 Ric`
near the regular time `t₀`. Then for every `ε > 0`, for all `t < t₀` close to `t₀`,
`d_{g_t}(σ(0), σ(d))² ≤ d² + (t₀ - t) (2d ∫₀^d Ric_{g_{t₀}}(σ', σ') + ε)`. -/
theorem eventually_sq_riemannianEDistOf_le {D : RealTimeInterval}
    {g : ℝ → SmoothRiemannianMetric I M} (hg : MetricFamilySmoothOn (I := I) (M := M) D g)
    {J : Set ℝ} (hsrf : IsSuperRicciFlowOn g J) {t₀ : ℝ} (ht₀ : t₀ ∈ D.regular)
    (hJ : J ∈ 𝓝 t₀) {σ : ℝ → M} (hσ : ContMDiff 𝓘(ℝ, ℝ) I 1 σ)
    (hunit : ∀ u, (g t₀).inner (σ u) (curveVelocity (I := I) σ u)
      (curveVelocity (I := I) σ u) = 1) {d : ℝ} (hd : 0 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[<] t₀, (riemannianEDistOf (I := I) (g t) (σ 0) (σ d)).toReal ^ 2 ≤
      d ^ 2 + (t₀ - t) * (2 * d * (∫ u in (0 : ℝ)..d, ricciTensor (I := I) (g t₀) (σ u)
        (curveVelocity (I := I) σ u) (curveVelocity (I := I) σ u)) + ε) := by
  have hvel : ∀ u ∈ Icc 0 d, curveVelocity (I := I) σ u ≠ 0 := fun u _ hv => by
    have h := hunit u
    rw [hv, map_zero] at h
    exact zero_ne_one h
  set L : ℝ → ℝ := fun s => arcLength (I := I) (g s) σ 0 d with hLdef
  obtain ⟨-, hL⟩ := hasDerivAt_arcLength_of_metricFamilySmoothOn hg ht₀ hσ hd hvel
  set L' := ∫ u in (0 : ℝ)..d, deriv (fun s => (g s).inner (σ u)) t₀
    (curveVelocity (I := I) σ u) (curveVelocity (I := I) σ u) /
      (2 * Real.sqrt ((g t₀).inner (σ u) (curveVelocity (I := I) σ u)
        (curveVelocity (I := I) σ u))) with hL'def
  set Rint := ∫ u in (0 : ℝ)..d, ricciTensor (I := I) (g t₀) (σ u)
    (curveVelocity (I := I) σ u) (curveVelocity (I := I) σ u) with hRintdef
  have hge : -Rint ≤ L' := neg_integral_ricci_le_arcLength_deriv hg hsrf ht₀ hJ hσ hd hunit
  have hL0 : L t₀ = d := by
    have h1 : L t₀ = ∫ _u in (0 : ℝ)..d, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      change Real.sqrt ((g t₀).inner (σ u) (curveVelocity (I := I) σ u)
        (curveVelocity (I := I) σ u)) = 1
      rw [hunit u, Real.sqrt_one]
    rw [h1, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hL0' : arcLength (I := I) (g t₀) σ 0 d = d := hL0
  have hsq : HasDerivAt (fun s => L s ^ 2) (2 * d * L') t₀ := by
    have e : (fun s => L s ^ 2) =
        fun s => arcLength (I := I) (g s) σ 0 d * arcLength (I := I) (g s) σ 0 d := by
      funext s
      simp only [hLdef, sq]
    rw [e]
    convert hL.mul hL using 1
    rw [hL0']
    ring
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hsq).mono_left
    (nhdsWithin_mono _ fun t (ht : t < t₀) => ne_of_lt ht)
  have hev := hslope.eventually (lt_mem_nhds (show 2 * d * L' - ε < 2 * d * L' by linarith))
  filter_upwards [hev, self_mem_nhdsWithin] with t ht htlt
  have htlt' : t < t₀ := htlt
  rw [slope_def_field, hL0] at ht
  have hneg : t - t₀ < 0 := by linarith
  rw [lt_div_iff_of_neg hneg] at ht
  have hdt : (riemannianEDistOf (I := I) (g t) (σ 0) (σ d)).toReal ≤ L t := by
    have h := edistOf_le_arcLength (I := I) (g t) hd (hσ.contMDiffOn (s := Icc 0 d))
    have hnn : 0 ≤ L t := by
      simp only [hLdef, arcLength]
      exact intervalIntegral.integral_nonneg hd fun _ _ => Real.sqrt_nonneg _
    exact ENNReal.toReal_le_of_le_ofReal hnn h
  have hd2 : (riemannianEDistOf (I := I) (g t) (σ 0) (σ d)).toReal ^ 2 ≤ L t ^ 2 :=
    pow_le_pow_left₀ ENNReal.toReal_nonneg hdt 2
  have hdL : 2 * d * (-Rint) ≤ 2 * d * L' := mul_le_mul_of_nonneg_left hge (by positivity)
  nlinarith

end RicciFlow.Geometry

end
