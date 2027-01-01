/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Geometry.RicciFlowSolution
import RicciFlow.Geometry.Flow.RicciFlow.LocalDistortion
import DifferentialGeometry.Geometry.Flow.RicciFlow.Evolution.Connection.Intrinsic
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Curvature.IndexCoefficients
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Shi.CurvatureDerivativeBounds
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.WithinSmoothness
import DifferentialGeometry.Geometry.Operator.Laplacian.LocalOrthonormalTrace
import DifferentialGeometry.Geometry.Exponential.NormalCoordinates.Frame
import DifferentialGeometry.Geometry.Operator.MetricComparison

/-!
# Lemma T: time transfer of derivative bounds along a Ricci flow

This file is Lemma T of the W0 design for Lemma 9.19(b) (checkpoint CP-G2b). Along a smooth Ricci
flow `g` on a slab `[t₁, t₂]` (the repository's `RicciFlow.Geometry.IsRicciFlowOn`; no
completeness, compactness or noncollapsing), the first and second derivatives of a fixed
(time-independent) smooth function `f` at a point `x` are transferred from the reference time
`t₂` to every time `s ∈ [t₁, t₂]`, under pointwise curvature hypotheses at `x` only:
`|Rm| ≤ K₀` on `[t₁, t₂]` and the Shi-shaped bound `|∇Rm|(σ) ≤ K₁ / √(σ - t₁)` at the interior
times, which is integrable at `t₁` but not bounded there.

## Main results

- `hasDerivAt_hessFun_of_isSolutionOn`: at a regular time, `∂ₜ Hess_{g_t} f(v, w) =
  -df(∂ₜΓ(w, v))`, from `Hess_g f - Hess_{g'} f = -df(∇ - ∇')` and the derivative of the
  connection difference.
- `abs_inner_leviCivitaVariation_le`: the Koszul bound `|g(∂ₜΓ(w, v), z)| ≤ 3 |∇Ric| |v| |w| |z|`.
- `continuousOn_hessFun_of_contMDiffOn`: `t ↦ Hess_{g_t} f(v, w)` is continuous up to the ends
  of the slab (only the chart Christoffel symbols depend on `t`). This is the endpoint
  continuity glue: two-sided time derivatives exist only at interior times.
- `metric_inner_le_of_curvDerivNorm_le` (**T1**): the metrics on the slab are
  `exp(2 n² K₀ (t₂ - t₁))`-comparable at `x`, from `|Ric| ≤ n² |Rm|`.
- `abs_hessFun_sub_le_of_isRicciFlowOn` (**T2**): `|Hess_{g_s} f - Hess_{g_{t₂}} f|(v, v) ≤
  6 √(n⁵) K₁ L^{3/2} √(t₂ - t₁) |∇f|_{g_{t₂}} |v|²_{g_{t₂}}`, by the monotonicity of
  `φ ± 2c √(σ - t₁)` on `[s, t₂]` (`|∇Ric| ≤ √(n⁵) |∇Rm|`).
- `abs_laplacian_le_of_abs_hessFun_le` (**T3**): a two-sided Hessian bound gives the Laplacian
  bound, by tracing over a `g_s`-orthonormal frame.
- `flow_derivative_bounds_of_hessFun_bound`: **Lemma T**, the combination: from
  `|∇f|_{g_{t₂}} ≤ G` and `|Hess_{g_{t₂}} f| ≤ B` at `x`, for every `s ∈ [t₁, t₂]`,
  `|∇f|_{g_s} ≤ √L G` and `|Δ_{g_s} f| ≤ n (B + 6 √(n⁵) K₁ L^{3/2} √(t₂ - t₁) G) L`.

The full Hessian at `t₂` is needed, not only the Laplacian: `Δ_{g_s} f` is the trace over a
`g_s`-orthonormal frame, which a bound on the `g_{t₂}`-trace alone does not control.
-/

noncomputable section

open Bundle Filter Function Manifold Set
open scoped ContDiff Manifold Topology

namespace RicciFlow.Geometry.ChartCutoff

open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow

section Derivative

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- At a regular time `t` of a Ricci flow solution, the Hessian of a time-independent smooth
function `f` has time derivative `-df(∂ₜΓ(w, v))`. -/
theorem hasDerivAt_hessFun_of_isSolutionOn {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) {t : ℝ} (ht : t ∈ D.regular)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) (v w : TangentSpace I x) :
    HasDerivAt (fun s => hessFun (S.family.metric s) f x v w)
      (-mvfderiv I f x (leviCivitaVariation S.family.metric t x w v)) t := by
  have hderiv : ∀ y (a b : TangentSpace I y), HasDerivAt
      (fun r => (S.family.metric r).inner y a b) (((-2 : ℝ) • S.ricci t) y (vec2 a b)) t := by
    intro y a b
    simpa [ContMDiffSection.coe_smul, Tensor0SSpace.smul_apply, SolutionOn.ricci,
      SolutionOn.ricciAt] using metricDerivAt S hS ⟨t, ht⟩ y a b
  have hA := leviCivita_difference_hasDerivAt_of_metricFamilySmoothOn hS.smoothMetric
    (D.regular_isOpen.mem_nhds ht) ((-2 : ℝ) • S.ricci t) hderiv x
  have hAwv := (hA.clm_apply (hasDerivAt_const t w)).clm_apply (hasDerivAt_const t v)
  simp only [ContinuousLinearMap.map_zero, add_zero] at hAwv
  have hdf := (mvfderiv I f x).hasFDerivAt.comp_hasDerivAt t hAwv
  have hfun : (fun s => hessFun (S.family.metric s) f x v w) = fun s =>
      hessFun (S.family.metric t) f x v w - (mvfderiv I f x ∘ fun s =>
        CovariantDerivative.difference (LeviCivita (S.family.metric s))
          (LeviCivita (S.family.metric t)) x w v) s := by
    funext s
    have h := hessFun_sub_eq_neg_mvfderiv_connectionDifference (S.family.metric s)
      (S.family.metric t) isOpen_univ hf.contMDiffOn (mem_univ x) v w
    simp only [comp_apply]
    linarith
  rw [hfun]
  exact hdf.const_sub _

/-- **Koszul bound for the connection variation along a Ricci flow**:
`|g(∂ₜΓ(w, v), z)| ≤ 3 |∇Ric| |v| |w| |z|`. -/
theorem abs_inner_leviCivitaVariation_le {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) {t : ℝ} (ht : t ∈ D.regular)
    (x : M) (v w z : TangentSpace I x) :
    |(S.family.metric t).inner x (leviCivitaVariation S.family.metric t x w v) z| ≤
      3 * Real.sqrt (normSq0S (S.family.metric t) x 3
        (totalNabla0SFun 2 (S.base.connection t) (S.ricci t) x)) *
        (Real.sqrt ((S.family.metric t).inner x v v) *
          Real.sqrt ((S.family.metric t).inner x w w) *
          Real.sqrt ((S.family.metric t).inner x z z)) := by
  have h := leviCivita_variation_pair_eq_neg_ricci_cov_deriv S hS ⟨t, ht⟩ x v w z
  set T := totalNabla0SFun 2 (S.base.connection t) (S.ricci t) x with hT_def
  set N := Real.sqrt (normSq0S (S.family.metric t) x 3 T) with hN_def
  have hT : ∀ a b c : TangentSpace I x,
      totalNabla0SFun 2 (LeviCivita (S.family.metric t)) (S.ricci t) x
        (Fin.cons a (vec2 b c)) = T ![a, b, c] := by
    intro a b c
    have e : (Fin.cons a (vec2 b c) : Fin 3 → TangentSpace I x) = ![a, b, c] := by
      funext i; fin_cases i <;> rfl
    rw [e]
    rfl
  have hb : ∀ a b c : TangentSpace I x, |T ![a, b, c]| ≤
      N * (Real.sqrt ((S.family.metric t).inner x a a) *
        Real.sqrt ((S.family.metric t).inner x b b) *
        Real.sqrt ((S.family.metric t).inner x c c)) := by
    intro a b c
    have h3 := abs_apply_le_norm0S (S.family.metric t) x 3 T ![a, b, c]
    simpa only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_assoc] using h3
  rw [h, hT, hT, hT]
  set a := Real.sqrt ((S.family.metric t).inner x v v)
  set b := Real.sqrt ((S.family.metric t).inner x w w)
  set c := Real.sqrt ((S.family.metric t).inner x z z)
  have h1 := hb v w z
  have h2 := hb w v z
  have h3 := hb z v w
  have e2 : N * (b * a * c) = N * (a * b * c) := by ring
  have e3 : N * (c * a * b) = N * (a * b * c) := by ring
  rw [e2] at h2
  rw [e3] at h3
  have habs : |-T ![v, w, z] - T ![w, v, z] + T ![z, v, w]| ≤
      |T ![v, w, z]| + |T ![w, v, z]| + |T ![z, v, w]| := by
    calc _ ≤ |-T ![v, w, z] - T ![w, v, z]| + |T ![z, v, w]| := abs_add_le _ _
      _ ≤ |-T ![v, w, z]| + |T ![w, v, z]| + |T ![z, v, w]| := by
          gcongr
          exact abs_sub _ _
      _ = _ := by rw [abs_neg]
  linarith

end Derivative

section Continuity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **The Hessian of a fixed function is continuous in time up to the ends** of a time set on
which the metric is jointly smooth: in the centred chart only the Christoffel symbols depend on
the time. -/
theorem continuousOn_hessFun_of_contMDiffOn (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    (f : M → ℝ) (x : M) (v w : TangentSpace I x) :
    ContinuousOn (fun t => hessFun (g t) f x v w) J := by
  have hG := chartGramFamilySmoothWithinOn_of_contMDiffOn g x
    (chartGramMatrix_joint_contMDiffOn g J hg x)
  set e₀ := extChartAt I x x with he₀_def
  have he₀ : e₀ ∈ interior (extChartAt I x).target := by
    rw [(isOpen_extChartAt_target x).interior_eq]
    exact mem_extChartAt_target x
  have hΓ : ∀ i j k, ContinuousOn (fun t => chartChristoffel (g t) x i j k e₀) J := by
    intro i j k t₀ ht₀
    have hc := (chartChristoffel_contDiffWithinAt g x hG i j k ht₀ he₀).continuousWithinAt
    exact hc.comp (f := fun t : ℝ => (t, e₀))
      (continuous_id.prodMk continuous_const).continuousWithinAt (fun t ht => ⟨ht, he₀⟩)
  simp only [hessFun_apply, chartHessianTensor_def]
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
  refine continuousOn_const.mul (continuousOn_const.sub ?_)
  exact continuousOn_finsetSum _ fun k _ => (hΓ i j k).mul continuousOn_const

end Continuity

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] in
/-- `|Ric| ≤ n² |Rm|` for the Ricci tensor of the solution data of a metric family. -/
theorem sqrt_normSq0S_ricciAt_le_curvDerivNorm (g : ℝ → SmoothRiemannianMetric I M)
    (D : RealTimeInterval) (s : ℝ) (y : M) :
    Real.sqrt (normSq0S (g s) y 2 ((RicciFlow.Geometry.toSolutionOn g D).ricciAt s y)) ≤
      (Module.finrank ℝ E : ℝ) ^ 2 * CheegerGromovCompactness.curvDerivNorm 0 (g s) y := by
  have h := CheegerGromovCompactness.sqrt_normSq0S_ricCovTower_le_curvDerivNorm (g s) 0 y
  have hn : Real.sqrt ((Module.finrank ℝ E : ℝ) ^ (2 + 0 + 2)) =
      (Module.finrank ℝ E : ℝ) ^ 2 := by
    rw [show (2 + 0 + 2 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sqrt_sq (by positivity)]
  rw [hn] at h
  exact h

/-- **Lemma T1 (metric distortion).** Along a smooth Ricci flow on `[t₁, t₂]` with `|Rm| ≤ K` at
`x`, the metrics at any two times of the slab are comparable at `x` with factor
`exp(2 n² K (t₂ - t₁))`. -/
theorem metric_inner_le_of_curvDerivNorm_le (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g J) {t₁ t₂ : ℝ} (h12 : t₁ < t₂)
    (hJ : Icc t₁ t₂ ⊆ J) {x : M} {K : ℝ}
    (hRm : ∀ σ ∈ Icc t₁ t₂, CheegerGromovCompactness.curvDerivNorm 0 (g σ) x ≤ K)
    {s t : ℝ} (hs : s ∈ Icc t₁ t₂) (ht : t ∈ Icc t₁ t₂) (v : TangentSpace I x) :
    (g s).inner x v v ≤
      Real.exp (2 * ((Module.finrank ℝ E : ℝ) ^ 2 * K) * (t₂ - t₁)) * (g t).inner x v v := by
  have hS := hg.isSolutionOn_closed h12 hJ
  have hK : 0 ≤ K := (Real.sqrt_nonneg _).trans (hRm t₁ (left_mem_Icc.2 h12.le))
  have hK' : 0 ≤ (Module.finrank ℝ E : ℝ) ^ 2 * K := by positivity
  have h := metric_inner_le_exp_of_local_ricci_norm _ hS (a := t₁) (b := t₂)
    (K := (Module.finrank ℝ E : ℝ) ^ 2 * K) (Ω := {x}) (fun _ hr => hr) (fun _ hr => hr)
    (fun r hr y hy => by
      rw [mem_singleton_iff] at hy
      subst hy
      exact (sqrt_normSq0S_ricciAt_le_curvDerivNorm g _ r y).trans
        (mul_le_mul_of_nonneg_left (hRm r hr) (by positivity))) hs ht rfl v
  refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_)
    (metric_inner_self_nonneg _ _ _))
  have hst : |s - t| ≤ t₂ - t₁ := by
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  exact mul_le_mul_of_nonneg_left hst (by positivity)

omit [I.Boundaryless] [T2Space M] in
/-- Gradients under comparable metrics: if `g ≤ L g'` at `x`, then `|∇' f|²_{g'} ≤ L |∇f|²_g`. -/
theorem inner_gradientFun_le_of_metric_le (g g' : SmoothRiemannianMetric I M) (f : M → ℝ)
    (x : M) {L : ℝ} (hL : ∀ v : TangentSpace I x, g.inner x v v ≤ L * g'.inner x v v) :
    g'.inner x (gradientFun g' f x) (gradientFun g' f x) ≤
      L * g.inner x (gradientFun g f x) (gradientFun g f x) :=
  inner_gradFun_le_of_metric_lower_bound g g' f x L hL

end Comparison

section Drift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Lemma T2 (Hessian drift).** Let `g` be a smooth Ricci flow on `[t₁, t₂]`, `f` a smooth
time-independent function, and at the point `x` let the metrics be `L`-comparable to `g t₂` and
`|∇Rm|(σ) ≤ K₁ / √(σ - t₁)` at the interior times (the Shi shape, integrable at `t₁`). Then for
every `s ∈ [t₁, t₂]`, `|Hess_{g s} f(v, v) - Hess_{g t₂} f(v, v)|` is at most
`6 √(n⁵) K₁ L^{3/2} √(t₂ - t₁) |∇f|_{g t₂} |v|²_{g t₂}`. -/
theorem abs_hessFun_sub_le_of_isRicciFlowOn (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : RicciFlow.Geometry.IsRicciFlowOn g J) {t₁ t₂ : ℝ} (h12 : t₁ < t₂)
    (hJ : Icc t₁ t₂ ⊆ J) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {x : M} {L K₁ : ℝ}
    (hL0 : 0 ≤ L) (hK₁ : 0 ≤ K₁)
    (hL : ∀ σ ∈ Icc t₁ t₂, ∀ v : TangentSpace I x, (g σ).inner x v v ≤ L * (g t₂).inner x v v)
    (hL' : ∀ σ ∈ Icc t₁ t₂, ∀ v : TangentSpace I x,
      (g t₂).inner x v v ≤ L * (g σ).inner x v v)
    (hK : ∀ σ ∈ Ioo t₁ t₂,
      CheegerGromovCompactness.curvDerivNorm 1 (g σ) x ≤ K₁ / Real.sqrt (σ - t₁))
    {s : ℝ} (hs : s ∈ Icc t₁ t₂) (v : TangentSpace I x) :
    |hessFun (g s) f x v v - hessFun (g t₂) f x v v| ≤
      6 * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 5) * K₁ * (L * Real.sqrt L) *
        Real.sqrt (t₂ - t₁) *
        Real.sqrt ((g t₂).inner x (gradientFun (g t₂) f x) (gradientFun (g t₂) f x)) *
        (g t₂).inner x v v := by
  set D := RealTimeInterval.closed t₁ t₂ h12.le with hD_def
  set S := RicciFlow.Geometry.toSolutionOn g D with hS_def
  have hS : IsSolutionOn S := hg.isSolutionOn_closed h12 hJ
  set n5 := Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 5) with hn5_def
  set G := Real.sqrt ((g t₂).inner x (gradientFun (g t₂) f x) (gradientFun (g t₂) f x))
    with hG_def
  set V := (g t₂).inner x v v with hV_def
  have hV0 : 0 ≤ V := metric_inner_self_nonneg _ _ _
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  set c := 3 * n5 * K₁ * (L * Real.sqrt L) * G * V with hc_def
  have hc0 : 0 ≤ c := by positivity
  set φ : ℝ → ℝ := fun σ => hessFun (g σ) f x v v with hφ_def
  -- the derivative of the Hessian at interior times, and its bound
  have hφd : ∀ σ ∈ Ioo t₁ t₂, HasDerivAt φ
      (-mvfderiv I f x (leviCivitaVariation g σ x v v)) σ := fun σ hσ =>
    hasDerivAt_hessFun_of_isSolutionOn S hS hσ hf x v v
  have hφb : ∀ σ ∈ Ioo t₁ t₂,
      |mvfderiv I f x (leviCivitaVariation g σ x v v)| ≤ c / Real.sqrt (σ - t₁) := by
    intro σ hσ
    have hσI : σ ∈ Icc t₁ t₂ := Ioo_subset_Icc_self hσ
    set Gσ := gradientFun (g σ) f x with hGσ_def
    have hdual : mvfderiv I f x (leviCivitaVariation g σ x v v) =
        (g σ).inner x (leviCivitaVariation g σ x v v) Gσ := by
      rw [(g σ).symm]
      exact (inner_gradientFun (g σ) f x _).symm
    rw [hdual]
    have hkos := abs_inner_leviCivitaVariation_le S hS hσ x v v Gσ
    have hN := sqrt_nablaRicci_le_of_curvDerivNorm S σ x _ le_rfl
    change Real.sqrt (normSq0S (g σ) x 3
      (totalNabla0SFun 2 (S.base.connection σ) (S.ricci σ) x)) ≤
        n5 * CheegerGromovCompactness.curvDerivNorm 1 (g σ) x at hN
    change |(g σ).inner x (leviCivitaVariation g σ x v v) Gσ| ≤
      3 * Real.sqrt (normSq0S (g σ) x 3
        (totalNabla0SFun 2 (S.base.connection σ) (S.ricci σ) x)) *
        (Real.sqrt ((g σ).inner x v v) * Real.sqrt ((g σ).inner x v v) *
          Real.sqrt ((g σ).inner x Gσ Gσ)) at hkos
    have hvv : Real.sqrt ((g σ).inner x v v) * Real.sqrt ((g σ).inner x v v) ≤ L * V := by
      rw [Real.mul_self_sqrt (metric_inner_self_nonneg _ _ _)]
      exact hL σ hσI v
    have hgrad : Real.sqrt ((g σ).inner x Gσ Gσ) ≤ Real.sqrt L * G := by
      rw [hG_def, ← Real.sqrt_mul hL0]
      exact Real.sqrt_le_sqrt (inner_gradientFun_le_of_metric_le (g t₂) (g σ) f x (hL' σ hσI))
    have hNb : Real.sqrt (normSq0S (g σ) x 3
        (totalNabla0SFun 2 (S.base.connection σ) (S.ricci σ) x)) ≤
          n5 * (K₁ / Real.sqrt (σ - t₁)) :=
      hN.trans (mul_le_mul_of_nonneg_left (hK σ hσ) (Real.sqrt_nonneg _))
    refine hkos.trans ?_
    have hσpos : 0 < Real.sqrt (σ - t₁) := Real.sqrt_pos.2 (sub_pos.2 hσ.1)
    calc 3 * Real.sqrt (normSq0S (g σ) x 3
          (totalNabla0SFun 2 (S.base.connection σ) (S.ricci σ) x)) *
          (Real.sqrt ((g σ).inner x v v) * Real.sqrt ((g σ).inner x v v) *
            Real.sqrt ((g σ).inner x Gσ Gσ)) ≤
          3 * (n5 * (K₁ / Real.sqrt (σ - t₁))) * ((L * V) * (Real.sqrt L * G)) := by
          gcongr
      _ = c / Real.sqrt (σ - t₁) := by
          rw [hc_def]
          field_simp
  -- the barrier `B(σ) = 2c √(σ - t₁)`
  set B : ℝ → ℝ := fun σ => 2 * c * Real.sqrt (σ - t₁) with hB_def
  have hBd : ∀ σ ∈ Ioo t₁ t₂, HasDerivAt B (c / Real.sqrt (σ - t₁)) σ := by
    intro σ hσ
    have hpos : σ - t₁ ≠ 0 := (sub_pos.2 hσ.1).ne'
    have h1 : HasDerivAt (fun y => 2 * c * Real.sqrt (y - t₁))
        (2 * c * (1 / (2 * Real.sqrt (σ - t₁)))) σ :=
      (((hasDerivAt_id' σ).sub_const t₁).sqrt hpos).const_mul (2 * c)
    have hne : Real.sqrt (σ - t₁) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 hσ.1)).ne'
    convert h1 using 1
    field_simp
  have hBc : Continuous B := by
    rw [hB_def]
    fun_prop
  have hφc : ContinuousOn φ (Icc t₁ t₂) :=
    continuousOn_hessFun_of_contMDiffOn g
      (hg.locallySmooth t₁ (hJ (left_mem_Icc.2 h12.le)) t₂ (hJ (right_mem_Icc.2 h12.le))
        h12.le).contMDiffOn f x v v
  have hsub : Icc s t₂ ⊆ Icc t₁ t₂ := Icc_subset_Icc hs.1 le_rfl
  have hint : interior (Icc s t₂) ⊆ Ioo t₁ t₂ := by
    rw [interior_Icc]
    exact Ioo_subset_Ioo_left hs.1
  have hmono₁ : MonotoneOn (fun σ => φ σ + B σ) (Icc s t₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s t₂) ((hφc.mono hsub).add hBc.continuousOn)
      (fun σ hσ =>
        ((hφd σ (hint hσ)).add (hBd σ (hint hσ))).differentiableAt.differentiableWithinAt)
      fun σ hσ => ?_
    rw [show (fun σ => φ σ + B σ) = φ + B from rfl,
      ((hφd σ (hint hσ)).add (hBd σ (hint hσ))).deriv]
    have := hφb σ (hint hσ)
    have := le_abs_self (mvfderiv I f x (leviCivitaVariation g σ x v v))
    linarith
  have hmono₂ : MonotoneOn (fun σ => B σ - φ σ) (Icc s t₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s t₂) (hBc.continuousOn.sub (hφc.mono hsub))
      (fun σ hσ =>
        ((hBd σ (hint hσ)).sub (hφd σ (hint hσ))).differentiableAt.differentiableWithinAt)
      fun σ hσ => ?_
    rw [show (fun σ => B σ - φ σ) = B - φ from rfl,
      ((hBd σ (hint hσ)).sub (hφd σ (hint hσ))).deriv]
    have := hφb σ (hint hσ)
    have := neg_abs_le (mvfderiv I f x (leviCivitaVariation g σ x v v))
    linarith
  have hs₁ : s ∈ Icc s t₂ := left_mem_Icc.2 hs.2
  have ht₂ : t₂ ∈ Icc s t₂ := right_mem_Icc.2 hs.2
  have h1 := hmono₁ hs₁ ht₂ hs.2
  have h2 := hmono₂ hs₁ ht₂ hs.2
  have hBs : 0 ≤ B s := by
    rw [hB_def]
    positivity
  have hBt : B t₂ = 2 * c * Real.sqrt (t₂ - t₁) := rfl
  change |φ s - φ t₂| ≤ _
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

end Drift

section Laplacian

open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates (normalBasis normalBasis_inner)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Lemma T3 (Laplacian from a Hessian bound).** If `|Hess_g f(v, v)| ≤ B |v|²_{g₀}` for all `v`
at `x` and `g₀ ≤ L g` there, then `|Δ_g f(x)| ≤ n B L`: trace over a `g`-orthonormal frame. -/
theorem abs_laplacian_le_of_abs_hessFun_le (g g₀ : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) {L B : ℝ} (hB : 0 ≤ B)
    (hL : ∀ v : TangentSpace I x, g₀.inner x v v ≤ L * g.inner x v v)
    (hH : ∀ v : TangentSpace I x, |hessFun g f x v v| ≤ B * g₀.inner x v v) :
    |laplacian (LeviCivita g) g f x| ≤ Module.finrank ℝ E * (B * L) := by
  rw [laplacian_eq_sum_hessFun_of_contMDiffOn_orthonormal g isOpen_univ hf.contMDiffOn
    (mem_univ x) (normalBasis g x)
    (normalBasis_inner g x)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |hessFun g f x (normalBasis g x i)
        (normalBasis g x i)| ≤
        ∑ _i : Fin (Module.finrank ℝ E), B * L := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 := hH (normalBasis g x i)
        have h2 := hL (normalBasis g x i)
        rw [normalBasis_inner, ite_eq_left_iff.2 (fun h => absurd rfl h), mul_one] at h2
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hB)
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Lemma T (time transfer of first and second derivatives).** Let `g` be a smooth Ricci flow on
`[t₁, t₂]` and `f` a smooth time-independent function. Suppose that at the point `x`:
`|Rm| ≤ K₀` on `[t₁, t₂]`, `|∇Rm|(σ) ≤ K₁ / √(σ - t₁)` at the interior times,
`|∇f|_{g t₂} ≤ G` and `|Hess_{g t₂} f| ≤ B g t₂`. Then for every `s ∈ [t₁, t₂]` and every
`L ≥ exp(2 n² K₀ (t₂ - t₁))`: `|∇f|_{g s} ≤ √L G` and
`|Δ_{g s} f| ≤ n (B + 6 √(n⁵) K₁ L^{3/2} √(t₂ - t₁) G) L`. -/
theorem flow_derivative_bounds_of_hessFun_bound (g : ℝ → SmoothRiemannianMetric I M)
    {J : Set ℝ} (hg : RicciFlow.Geometry.IsRicciFlowOn g J) {t₁ t₂ : ℝ} (h12 : t₁ < t₂)
    (hJ : Icc t₁ t₂ ⊆ J) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {x : M}
    {K₀ K₁ G B L : ℝ} (hK₁ : 0 ≤ K₁) (hB : 0 ≤ B)
    (hL : Real.exp (2 * ((Module.finrank ℝ E : ℝ) ^ 2 * K₀) * (t₂ - t₁)) ≤ L)
    (hRm : ∀ σ ∈ Icc t₁ t₂, CheegerGromovCompactness.curvDerivNorm 0 (g σ) x ≤ K₀)
    (hDRm : ∀ σ ∈ Ioo t₁ t₂,
      CheegerGromovCompactness.curvDerivNorm 1 (g σ) x ≤ K₁ / Real.sqrt (σ - t₁))
    (hG : Real.sqrt ((g t₂).inner x (gradientFun (g t₂) f x) (gradientFun (g t₂) f x)) ≤ G)
    (hH : ∀ v : TangentSpace I x, |hessFun (g t₂) f x v v| ≤ B * (g t₂).inner x v v)
    {s : ℝ} (hs : s ∈ Icc t₁ t₂) :
    Real.sqrt ((g s).inner x (gradientFun (g s) f x) (gradientFun (g s) f x)) ≤
        Real.sqrt L * G ∧
      |laplacian (LeviCivita (g s)) (g s) f x| ≤
        Module.finrank ℝ E * ((B + 6 * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 5) * K₁ *
          (L * Real.sqrt L) * Real.sqrt (t₂ - t₁) * G) * L) := by
  have hL0 : 0 ≤ L := (Real.exp_pos _).le.trans hL
  have ht₂ : t₂ ∈ Icc t₁ t₂ := right_mem_Icc.2 h12.le
  have hcmp : ∀ σ ∈ Icc t₁ t₂, ∀ τ ∈ Icc t₁ t₂, ∀ v : TangentSpace I x,
      (g σ).inner x v v ≤ L * (g τ).inner x v v := fun σ hσ τ hτ v =>
    (metric_inner_le_of_curvDerivNorm_le g hg h12 hJ hRm hσ hτ v).trans
      (mul_le_mul_of_nonneg_right hL (metric_inner_self_nonneg _ _ _))
  have hG0 : 0 ≤ G := (Real.sqrt_nonneg _).trans hG
  refine ⟨?_, ?_⟩
  · have h := inner_gradientFun_le_of_metric_le (g t₂) (g s) f x (hcmp t₂ ht₂ s hs)
    calc Real.sqrt ((g s).inner x (gradientFun (g s) f x) (gradientFun (g s) f x)) ≤
        Real.sqrt (L * (g t₂).inner x (gradientFun (g t₂) f x) (gradientFun (g t₂) f x)) :=
          Real.sqrt_le_sqrt h
      _ = Real.sqrt L *
          Real.sqrt ((g t₂).inner x (gradientFun (g t₂) f x) (gradientFun (g t₂) f x)) :=
          Real.sqrt_mul hL0 _
      _ ≤ Real.sqrt L * G := mul_le_mul_of_nonneg_left hG (Real.sqrt_nonneg _)
  · set δ := 6 * Real.sqrt ((Module.finrank ℝ E : ℝ) ^ 5) * K₁ * (L * Real.sqrt L) *
      Real.sqrt (t₂ - t₁) with hδ_def
    have hδ : 0 ≤ δ := by positivity
    refine abs_laplacian_le_of_abs_hessFun_le (g s) (g t₂) hf x (by positivity)
      (hcmp t₂ ht₂ s hs) fun v => ?_
    have hdrift := abs_hessFun_sub_le_of_isRicciFlowOn g hg h12 hJ hf hL0 hK₁
      (fun σ hσ => hcmp σ hσ t₂ ht₂) (fun σ hσ => hcmp t₂ ht₂ σ hσ) hDRm hs v
    have hV := metric_inner_self_nonneg (g t₂) x v
    have hdrift' : |hessFun (g s) f x v v - hessFun (g t₂) f x v v| ≤
        δ * G * (g t₂).inner x v v :=
      hdrift.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hG hδ) hV)
    have htri : |hessFun (g s) f x v v| ≤
        |hessFun (g s) f x v v - hessFun (g t₂) f x v v| + |hessFun (g t₂) f x v v| := by
      have := abs_add_le (hessFun (g s) f x v v - hessFun (g t₂) f x v v)
        (hessFun (g t₂) f x v v)
      rwa [sub_add_cancel] at this
    have := hH v
    nlinarith

end Laplacian

end RicciFlow.Geometry.ChartCutoff
