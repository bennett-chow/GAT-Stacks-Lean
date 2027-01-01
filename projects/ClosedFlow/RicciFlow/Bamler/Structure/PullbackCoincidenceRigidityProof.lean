/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.PullbackCoincidenceRigidityPrime
import DifferentialGeometry.Geometry.Geodesic.Naturality.PullbackChartGeodesic
import DifferentialGeometry.Analysis.ODE.GeodesicLimits.ShortGeodesicsManifold
import DifferentialGeometry.Geometry.Metric.Pullback.FiniteCoefficients
import DifferentialGeometry.Geometry.Metric.Distance.Topology
import DifferentialGeometry.Analysis.Calculus.MapConvergence.EventualCongruence

/-! # Coincidence rigidity in dimension `4`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`, TeX line
~7147: `N = ℝⁿ`, so the developing charts are injective. This file proves
`PullbackCoincidenceRigidityStatement'` (`pullbackCoincidenceRigidity'`) in three layers.

* `RescaledShortGeodesicsStatement` (pure analysis, LFR09 rescaled): coefficient fields `bᵢ` on
  open sets exhausting `E`, converging in `C²` on compact sets to `⟪·, ·⟫`. For every `R`, along a
  subsequence, any two points of `B(0, R)` are joined by a chart `bᵢ`-geodesic. Its points have
  norm `≤ LR`, and its `bᵢ`-speed is `≤ LR`. The proof uses a diagonal choice of indices, LFR09
  (`exists_short_geodesics_of_metric_C2_eventually`) for `y ↦ bᵢ(λy)` on `B(0, 2)`, and the
  rescaling `σ = λγ` of the chart geodesic equation.
* `PullbackCoincidenceRigidityModelStatement`: the coincidence rigidity for maps defined on the
  model space `E`. Suppose a subsequence of maps is not injective. A short chart geodesic joins two
  points with the same image. G10b (`eq_of_pullback_geodesic_loop`) makes it constant, which is a
  contradiction. The closed manifold is given the Riemannian distance of `gᵢ`
  (`SmoothRiemannianMetric.toPseudoMetricSpace`).
* `pullbackCoincidenceRigidity'_of_model`: transfer from `ℝ⁴` to `E` along a linear isometry
  `E ≃ ℝ⁴`. This uses `finrank ℝ E = 4`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry (pullbackMetricCoefficients pullbackMetricCoefficients_apply)
open DifferentialGeometry.MetricKoszul (raisedKoszulOp raisedKoszulOp_apply koszulCov)
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Riesz identification of `E` with its dual, used by the chart geodesic equation. -/
local instance coincidenceRigidityDual : ContinuousDualEquiv E :=
  IsCoercive.continuousDualEquivOfFiniteDimensional

/-! ## The children -/

/-- **Child A: rescaled short chart geodesics** (LFR09, rescaled; pure analysis). Coefficient
fields `bᵢ`, `C²` on open sets `Uᵢ` exhausting `E`, converge in `C²` on compact sets to the
inner product. Then for every `R` there are `L > 0` and a subsequence `φ` such that, eventually,
any `x, y ∈ B(0, R)` are joined by a solution `γ : [0, 1] → U_{φ k}` of the chart geodesic
equation of `b_{φ k}` with `‖γ t‖ ≤ LR` and `b_{φ k}`-speed `≤ LR`.

*Why true.* Choose indices `iₖ` so that `B̄(0, 2(k + 1)) ⊆ U_{iₖ}` and the `C²` distance of
`b_{iₖ}` to `⟪·, ·⟫` on that ball is `≤ (k + 1)⁻³`. Then `dₖ(y) = b_{iₖ}((k + 1)y)` converges in
`C²` to `⟪·, ·⟫` on `B̄(0, 2)`. LFR09 gives `τ, L₀`. Eventually `2R/(k + 1) ≤ τ`, so the points
`x/(k + 1), y/(k + 1)` are joined by a `dₖ`-geodesic `γ̃` in `B(0, 2)` with coordinate and
metric speed `≤ L₀‖y - x‖/(k + 1)`. Then `σ = (k + 1)γ̃` is a `b_{iₖ}`-geodesic from `x` to
`y`: the Koszul operator is linear in the derivative slot, and the equation is quadratic in the
velocity. It satisfies `‖σ t‖ ≤ R + 2L₀R` and has `b`-speed `≤ 2L₀R`. Take `L = 1 + 2L₀`.

*Refute pass.* The limit is the constant coercive form, so LFR09 applies. `L` and `φ` may
depend on `R`, and only a subsequence is claimed, which is all the consumer uses. The bounds
are stated with `R`, and `R > 0` whenever the ball is nonempty. -/
def RescaledShortGeodesicsStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (U : ℕ → Set E) (b : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ),
  (∀ i, IsOpen (U i)) → (∀ K : Set E, IsCompact K → ∀ᶠ i in atTop, K ⊆ U i) →
  (∀ i, ContDiffOn ℝ 2 (b i) (U i)) →
  (∀ K : Set E, IsCompact K →
    MapCPConvergenceOn K 2 b (fun _ => (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ))) →
  ∀ R : ℝ, ∃ L : ℝ, 0 < L ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᶠ k in atTop,
    ∀ x ∈ Metric.ball (0 : E) R, ∀ y ∈ Metric.ball (0 : E) R, ∃ γ γ' : ℝ → E,
      γ 0 = x ∧ γ 1 = y ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U (φ k) ∧ ‖γ t‖ ≤ L * R ∧
        HasDerivWithinAt γ (γ' t) (Icc 0 1) t ∧
        HasDerivWithinAt γ' (-(raisedKoszulOp (b (φ k) (γ t)) (fderiv ℝ (b (φ k)) (γ t))
          (γ' t) (γ' t))) (Icc 0 1) t ∧
        b (φ k) (γ t) (γ' t) (γ' t) ≤ (L * R) ^ 2

/-- **Child B: coincidence rigidity on the model space.** This is
`PullbackCoincidenceRigidityStatement'` for maps `Fᵢ : E → Mᵢ` on the model space, with the inner
product of `E` as the limit. It has no dimension hypothesis: `Fᵢ` already goes between
manifolds of the same dimension.

*Why true.* Suppose that along a subsequence `Fᵢ` is not injective on `B(0, R)`. Child A gives
`L`, and short chart geodesics `γ` joining the coincident points, with `‖γ‖ ≤ LR` and
`b`-speed `≤ LR`. Set `ρ = LR + 1`. Eventually `bᵢ` is within `1/2` of `⟪·, ·⟫` on `B̄(0, ρ)`,
so `dFᵢ` is injective there. `exp` at `Fᵢ(γ(1/2))` is injective on the `ρ`-ball. G10b then gives
`γ 0 = γ 1`, which is a contradiction. -/
def PullbackCoincidenceRigidityModelStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (X : ℕ → ClosedUnitRicciSource.{u} E) (t : ℕ → ℝ) (U : ℕ → Set E)
    (F : ∀ i, E → (X i).data.M),
  (∀ i, IsOpen (U i)) →
  (∀ K : Set E, IsCompact K → ∀ᶠ i in atTop, K ⊆ U i) →
  (∀ i, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (F i) (U i)) →
  (∀ K : Set E, IsCompact K → MapCPConvergenceOn K 2
    (fun i => pullbackMetricCoefficients ((X i).data.S.base.metric (t i)) (F i))
    (fun _ => (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ))) →
  (∀ ρ : ℝ, ∀ᶠ i in atTop, ∀ x ∈ Metric.ball (0 : E) ρ,
    InjOn (DifferentialGeometry.Geometry.Riemannian.Exponential.expMap
        ((X i).data.S.base.metric (t i)) (F i x))
      {v | Real.sqrt (((X i).data.S.base.metric (t i)).inner (F i x) v v) < ρ}) →
  ∀ R : ℝ, ∀ᶠ i in atTop, InjOn (F i) (Metric.ball 0 R)

/-! ## Child A: rescaled short geodesics -/

omit [FiniteDimensional ℝ E] in
/-- Rescaling the argument by `c ≥ 1` multiplies the `r`-th derivative (`r ≤ 2`) by at most
`c²`. -/
private theorem coinRig_norm_iteratedFDeriv_comp_smul_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {h : E → F} {U : Set E} (hU : IsOpen U) (hh : ContDiffOn ℝ 2 h U)
    {c : ℝ} (hc : 1 ≤ c) {z : E} (hz : c • z ∈ U) {r : ℕ} (hr : r ≤ 2) :
    ‖iteratedFDeriv ℝ r (fun y => h (c • y)) z‖ ≤ c ^ 2 * ‖iteratedFDeriv ℝ r h (c • z)‖ := by
  set S : E →L[ℝ] E := c • ContinuousLinearMap.id ℝ E with hS
  have hSz : S z = c • z := rfl
  have hz' : S z ∈ U := hz
  have hSo : IsOpen (S ⁻¹' U) := hU.preimage S.continuous
  have h1 := S.iteratedFDerivWithin_comp_right hh hU.uniqueDiffOn hSo.uniqueDiffOn hz'
    (by exact_mod_cast hr)
  rw [iteratedFDerivWithin_of_isOpen r hSo hz', iteratedFDerivWithin_of_isOpen r hU hz'] at h1
  have hfun : (fun y => h (c • y)) = h ∘ S := rfl
  have hSn : ‖S‖ ≤ c := by
    rw [hS]
    refine (norm_smul_le c _).trans ?_
    rw [Real.norm_of_nonneg (by linarith)]
    exact mul_le_of_le_one_right (by linarith) ContinuousLinearMap.norm_id_le
  rw [hfun, h1, ← hSz]
  calc ‖(iteratedFDeriv ℝ r h (S z)).compContinuousLinearMap fun _ => S‖
      ≤ ‖iteratedFDeriv ℝ r h (S z)‖ * ∏ _i : Fin r, ‖S‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ = ‖iteratedFDeriv ℝ r h (S z)‖ * ‖S‖ ^ r := by rw [Finset.prod_const, Finset.card_fin]
    _ ≤ ‖iteratedFDeriv ℝ r h (S z)‖ * c ^ 2 := by
        gcongr
        exact (pow_le_pow_left₀ (norm_nonneg S) hSn r).trans (pow_le_pow_right₀ hc hr)
    _ = c ^ 2 * ‖iteratedFDeriv ℝ r h (S z)‖ := mul_comm _ _

/-- The raised Koszul operator is linear in the derivative slot. -/
private theorem raisedKoszulOp_smul_deriv (B : E →L[ℝ] E →L[ℝ] ℝ)
    (D : E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ) (u : E) :
    raisedKoszulOp B (c • D) u u = c • raisedKoszulOp B D u u := by
  have hkc : koszulCov (c • D) u u = c • koszulCov D u u := by
    ext w
    simp only [DifferentialGeometry.MetricKoszul.koszul_cov_apply,
      smul_apply, smul_eq_mul]
    ring
  rw [raisedKoszulOp_apply, raisedKoszulOp_apply, hkc, map_smul, map_smul]

/-- **Child A** (`RescaledShortGeodesicsStatement`): a diagonal choice of indices, LFR09 for the
rescaled fields `y ↦ b_{ιₖ}((k + 1)y)` on `B(0, 2)`, and the rescaling `σ = (k + 1)γ`. -/
theorem rescaledShortGeodesics : RescaledShortGeodesicsStatement E := by
  intro U b hUo hUK hb hconv R
  rcases le_or_gt R 0 with hR | hR
  · refine ⟨1, one_pos, id, strictMono_id, Eventually.of_forall fun k x hx => ?_⟩
    exact absurd (lt_of_le_of_lt (norm_nonneg x) (mem_ball_zero_iff.mp hx)) (not_lt.mpr hR)
  let δ : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hdiag : ∀ k : ℕ, ∀ᶠ i in atTop,
      Metric.closedBall (0 : E) (2 * ((k : ℝ) + 1)) ⊆ U i ∧
      ∀ r ≤ 2, ∀ z ∈ Metric.closedBall (0 : E) (2 * ((k : ℝ) + 1)),
        mapDerivNorm r (b i) (fun _ => δ) z ≤ (((k : ℝ) + 1) ^ 3)⁻¹ := by
    intro k
    have hK := isCompact_closedBall (0 : E) (2 * ((k : ℝ) + 1))
    obtain ⟨k0, hk0⟩ := hconv _ hK (((k : ℝ) + 1) ^ 3)⁻¹ (by positivity)
    filter_upwards [hUK _ hK, eventually_ge_atTop k0] with i hi hik
    exact ⟨hi, fun r hr z hz => hk0 i hik r hr z hz⟩
  obtain ⟨ι, hι, hιP⟩ := extraction_forall_of_eventually hdiag
  let d : ℕ → E → E →L[ℝ] E →L[ℝ] ℝ := fun k y => b (ι k) (((k : ℝ) + 1) • y)
  have hk1 : ∀ k : ℕ, 1 ≤ (k : ℝ) + 1 := fun k => by
    have := Nat.cast_nonneg (α := ℝ) k
    linarith
  have hball : ∀ (k : ℕ) (z : E), ‖z‖ ≤ 2 →
      ((k : ℝ) + 1) • z ∈ Metric.closedBall (0 : E) (2 * ((k : ℝ) + 1)) := by
    intro k z hz
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by linarith [hk1 k])]
    nlinarith [hk1 k, norm_nonneg z]
  have hd2 : ∀ k, ContDiffOn ℝ 2 (d k) (Metric.ball (0 : E) 2) := fun k =>
    (hb (ι k)).comp (contDiff_const_smul ((k : ℝ) + 1)).contDiffOn
      (fun z hz => (hιP k).1 (hball k z (mem_ball_zero_iff.mp hz).le))
  have hdconv : ∀ K : Set E, K ⊆ Metric.ball (0 : E) 2 →
      MapCPConvergenceOn K 2 d (fun _ => δ) := by
    intro K hK ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk r hr z hz => ?_⟩
    have hz2 := hball k z (mem_ball_zero_iff.mp (hK hz)).le
    have h1 := coinRig_norm_iteratedFDeriv_comp_smul_le (h := fun w => b (ι k) w - δ) (hUo (ι k))
      ((hb (ι k)).sub contDiffOn_const) (hk1 k) ((hιP k).1 hz2) hr
    have h2 := (hιP k).2 r hr _ hz2
    have hkN : (N : ℝ) ≤ k := by exact_mod_cast hk
    change ‖iteratedFDeriv ℝ r (fun y => b (ι k) (((k : ℝ) + 1) • y) - δ) z‖ ≤ ε
    calc ‖iteratedFDeriv ℝ r (fun y => b (ι k) (((k : ℝ) + 1) • y) - δ) z‖
        ≤ ((k : ℝ) + 1) ^ 2 *
          ‖iteratedFDeriv ℝ r (fun w => b (ι k) w - δ) (((k : ℝ) + 1) • z)‖ := h1
      _ ≤ ((k : ℝ) + 1) ^ 2 * (((k : ℝ) + 1) ^ 3)⁻¹ :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((k : ℝ) + 1)⁻¹ := by
          rw [show ((k : ℝ) + 1) ^ 3 = ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) by ring, mul_inv,
            ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      _ ≤ 1 / ((N : ℝ) + 1) := by
          rw [one_div]
          gcongr
      _ ≤ ε := hN.le
  have hco : IsCoercive δ := ⟨1, one_pos, fun u => by
    rw [one_mul]
    exact (real_inner_self_eq_norm_mul_norm u).ge⟩
  obtain ⟨τ, L₀, hτ, hL₀, hev⟩ :=
    DifferentialGeometry.Analysis.ODE.GeodesicLimits.exists_short_geodesics_of_metric_C2_eventually
      (U := Metric.ball (0 : E) 2) Metric.isOpen_ball (b := d) (bInf := fun _ => δ)
      (Eventually.of_forall hd2) contDiffOn_const (fun _ _ => hco)
      (fun K _ hKU => hdconv K hKU) (isCompact_closedBall (0 : E) 1)
      (Metric.closedBall_subset_ball (by norm_num))
  obtain ⟨N, hN⟩ := exists_nat_ge (max (2 * R / τ) R)
  refine ⟨1 + 2 * L₀, by positivity, ι, hι, ?_⟩
  filter_upwards [hev, eventually_ge_atTop N] with k hk hkN x hx y hy
  have hc1 := hk1 k
  set c : ℝ := (k : ℝ) + 1 with hc
  have hc0 : 0 < c := by linarith
  have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc0.ne'
  have hNc : max (2 * R / τ) R < c := by
    have : (N : ℝ) ≤ k := by exact_mod_cast hkN
    linarith
  have hxR := mem_ball_zero_iff.mp hx
  have hyR := mem_ball_zero_iff.mp hy
  have hD : ‖y - x‖ < 2 * R := (norm_sub_le y x).trans_lt (by linarith)
  have hinv0 : 0 ≤ c⁻¹ := inv_nonneg.mpr hc0.le
  have hx1 : c⁻¹ • x ∈ Metric.closedBall (0 : E) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hinv0, inv_mul_le_iff₀ hc0]
    nlinarith [le_max_right (2 * R / τ) R]
  have hnyx : ‖c⁻¹ • y - c⁻¹ • x‖ = c⁻¹ * ‖y - x‖ := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hinv0]
  have hτ' : ‖c⁻¹ • y - c⁻¹ • x‖ ≤ τ := by
    rw [hnyx, inv_mul_le_iff₀ hc0]
    have h2R : 2 * R / τ < c := lt_of_le_of_lt (le_max_left _ _) hNc
    rw [div_lt_iff₀ hτ] at h2R
    nlinarith
  obtain ⟨γ, γ', h0, h1, hγ⟩ := hk (c⁻¹ • x) hx1 (c⁻¹ • y) hτ'
  refine ⟨fun s => c • γ s, fun s => c • γ' s, ?_, ?_, fun s hs => ?_⟩
  · change c • γ 0 = x
    rw [h0, smul_inv_smul₀ hc0.ne']
  · change c • γ 1 = y
    rw [h1, smul_inv_smul₀ hc0.ne']
  obtain ⟨hγU, hγd, hγd', -, hsp⟩ := hγ s hs
  have hmem := (hιP k).1 (hball k (γ s) (mem_ball_zero_iff.mp hγU).le)
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := γ) (f' := γ')
    (C := L₀ * ‖c⁻¹ • y - c⁻¹ • x‖) (fun s hs => (hγ s hs).2.1)
    (fun s hs => (hγ s (Ico_subset_Icc_self hs)).2.2.2.1) s hs
  rw [hnyx, sub_zero] at hmv
  have hγs : ‖γ s‖ ≤ c⁻¹ * (‖x‖ + L₀ * ‖y - x‖) := by
    have h1' := norm_sub_norm_le (γ s) (γ 0)
    have hγ0 : ‖γ 0‖ = c⁻¹ * ‖x‖ := by rw [h0, norm_smul, Real.norm_of_nonneg hinv0]
    have hnn : 0 ≤ L₀ * (c⁻¹ * ‖y - x‖) := by positivity
    have hs1 : L₀ * (c⁻¹ * ‖y - x‖) * s ≤ L₀ * (c⁻¹ * ‖y - x‖) := by nlinarith [hs.2]
    nlinarith
  refine ⟨hmem, ?_, hγd.const_smul c, (hγd'.const_smul c).congr_deriv ?_, ?_⟩
  · change ‖c • γ s‖ ≤ (1 + 2 * L₀) * R
    rw [norm_smul, Real.norm_of_nonneg hc0.le]
    calc c * ‖γ s‖ ≤ c * (c⁻¹ * (‖x‖ + L₀ * ‖y - x‖)) := by gcongr
      _ = ‖x‖ + L₀ * ‖y - x‖ := by rw [← mul_assoc, hcc, one_mul]
      _ ≤ (1 + 2 * L₀) * R := by nlinarith [mul_le_mul_of_nonneg_left hD.le hL₀.le]
  · have hbd : DifferentiableAt ℝ (b (ι k)) (c • γ s) :=
      ((hb (ι k)).differentiableOn (by norm_num) _ hmem).differentiableAt
        ((hUo _).mem_nhds hmem)
    have hfd : fderiv ℝ (d k) (γ s) = c • fderiv ℝ (b (ι k)) (c • γ s) := by
      have hS : HasFDerivAt (fun z : E => c • z) (c • ContinuousLinearMap.id ℝ E) (γ s) :=
        (hasFDerivAt_id (γ s)).const_smul c
      have h := (hbd.hasFDerivAt.comp (γ s) hS).fderiv
      change fderiv ℝ (b (ι k) ∘ fun z : E => c • z) (γ s) = _
      rw [h]
      ext v w u
      simp
    change c • -(raisedKoszulOp (b (ι k) (c • γ s)) (fderiv ℝ (d k) (γ s)) (γ' s) (γ' s)) =
      -(raisedKoszulOp (b (ι k) (c • γ s)) (fderiv ℝ (b (ι k)) (c • γ s)) (c • γ' s)
        (c • γ' s))
    rw [hfd, raisedKoszulOp_smul_deriv]
    simp only [map_smul, smul_apply, smul_neg, smul_smul]
  · have hsp' : b (ι k) (c • γ s) (γ' s) (γ' s) ≤ (L₀ * (c⁻¹ * ‖y - x‖)) ^ 2 := by
      have h := hsp
      rw [hnyx] at h
      exact h
    have hsc : b (ι k) (c • γ s) (c • γ' s) (c • γ' s) =
        c ^ 2 * b (ι k) (c • γ s) (γ' s) (γ' s) := by
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    change b (ι k) (c • γ s) (c • γ' s) (c • γ' s) ≤ ((1 + 2 * L₀) * R) ^ 2
    calc b (ι k) (c • γ s) (c • γ' s) (c • γ' s)
        = c ^ 2 * b (ι k) (c • γ s) (γ' s) (γ' s) := hsc
      _ ≤ c ^ 2 * (L₀ * (c⁻¹ * ‖y - x‖)) ^ 2 := by gcongr
      _ = (L₀ * ‖y - x‖) ^ 2 := by
          rw [show c ^ 2 * (L₀ * (c⁻¹ * ‖y - x‖)) ^ 2 =
            (L₀ * ‖y - x‖) ^ 2 * (c * c⁻¹) ^ 2 by ring, hcc]
          ring
      _ ≤ ((1 + 2 * L₀) * R) ^ 2 := by
          have h0' : 0 ≤ L₀ * ‖y - x‖ := by positivity
          exact pow_le_pow_left₀ h0' (by nlinarith [mul_le_mul_of_nonneg_left hD.le hL₀.le]) 2

/-! ## Child B over child A -/

/-- **Child B from child A and G10b.** -/
theorem pullbackCoincidenceRigidityModel_of_shortGeodesics
    (hA : RescaledShortGeodesicsStatement E) :
    PullbackCoincidenceRigidityModelStatement.{u} E := by
  intro X t U F hUo hUK hF hconv hexp R
  by_contra hcon
  rw [Filter.not_eventually] at hcon
  obtain ⟨ψ, hψ, hbad⟩ := Filter.extraction_of_frequently_atTop hcon
  have hb2 : ∀ k, ContDiffOn ℝ 2 (pullbackMetricCoefficients
      ((X (ψ k)).data.S.base.metric (t (ψ k))) (F (ψ k))) (U (ψ k)) := fun k =>
    (((X (ψ k)).data.S.base.metric (t (ψ k))).contDiffOn_pullback_inner (r := ∞) (s := ∞)
      le_rfl (by simp) (hUo _) (hF _)).of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨L, hL, φ, hφ, hgeo⟩ := hA (fun k => U (ψ k))
    (fun k => pullbackMetricCoefficients ((X (ψ k)).data.S.base.metric (t (ψ k))) (F (ψ k)))
    (fun k => hUo _) (fun K hK => hψ.tendsto_atTop.eventually (hUK K hK)) hb2
    (fun K hK => (hconv K hK).comp_subseq hψ) R
  set ρ : ℝ := L * R + 1 with hρ
  have hθ : Tendsto (fun k => ψ (φ k)) atTop atTop :=
    hψ.tendsto_atTop.comp hφ.tendsto_atTop
  have hunif := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_of_cPConvergence
    (((hconv _ (isCompact_closedBall (0 : E) ρ)).comp_tendsto_atTop hθ).mono_order
      (Nat.zero_le 2))) (1 / 2) (by norm_num)
  obtain ⟨k, hgk, hck, hek⟩ := (hgeo.and (hunif.and (hθ.eventually (hexp ρ)))).exists
  apply hbad (φ k)
  intro x hx y hy hxy
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg x) (mem_ball_zero_iff.mp hx)
  have hLR : 0 ≤ L * R := mul_nonneg hL.le hR.le
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨γ, γ', h0, h1, hγ⟩ := hgk x hx y hy
  let g := (X (ψ (φ k))).data.S.base.metric (t (ψ (φ k)))
  let _ : PseudoMetricSpace (X (ψ (φ k))).data.M := g.toPseudoMetricSpace
  let _ : MetricSpace (X (ψ (φ k))).data.M := MetricSpace.ofT0PseudoMetricSpace _
  have hmetric : ∀ a b : (X (ψ (φ k))).data.M,
      riemannianEDistOf g a b = ENNReal.ofReal (dist a b) := fun a b => by
    rw [← edist_dist]
    rfl
  set V : Set E := U (ψ (φ k)) ∩ Metric.ball 0 ρ with hV
  have hVo : IsOpen V := (hUo _).inter Metric.isOpen_ball
  have hFV : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (F (ψ (φ k))) V :=
    ((hF _).mono inter_subset_left).of_le (WithTop.coe_le_coe.mpr le_top)
  let δ : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hinj : ∀ z ∈ V, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F (ψ (φ k))) z) := by
    intro z hz
    rw [injective_iff_map_eq_zero]
    intro (w : E) hw
    have hb0 : pullbackMetricCoefficients g (F (ψ (φ k))) z w w = 0 := by
      change (g.inner (F (ψ (φ k)) z) : E →L[ℝ] E →L[ℝ] ℝ)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F (ψ (φ k))) z w)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F (ψ (φ k))) z w) = 0
      rw [hw]
      simp
    have hd : ‖δ - pullbackMetricCoefficients g (F (ψ (φ k))) z‖ < 1 / 2 := by
      have h := hck z (Metric.ball_subset_closedBall hz.2)
      rwa [dist_eq_norm] at h
    have h3 := (δ - pullbackMetricCoefficients g (F (ψ (φ k))) z).le_opNorm₂ w w
    have hww : (δ - pullbackMetricCoefficients g (F (ψ (φ k))) z) w w = ‖w‖ ^ 2 := by
      rw [sub_apply, sub_apply, hb0, sub_zero]
      exact real_inner_self_eq_norm_sq w
    rw [hww, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h3
    have h4 : ‖δ - pullbackMetricCoefficients g (F (ψ (φ k))) z‖ * ‖w‖ * ‖w‖ ≤
        1 / 2 * ‖w‖ * ‖w‖ := by
      gcongr
    have h6 : ‖w‖ ^ 2 ≤ 1 / 2 * ‖w‖ * ‖w‖ := h3.trans h4
    have h5 : ‖w‖ ^ 2 ≤ 0 := by nlinarith
    have hw0 : ‖w‖ = 0 := le_antisymm (by nlinarith [norm_nonneg w]) (norm_nonneg w)
    have hw1 : w = 0 := norm_eq_zero.mp hw0
    exact hw1
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hγV : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ V := fun s hs =>
    ⟨(hγ s hs).1, mem_ball_zero_iff.mpr (by linarith [(hγ s hs).2.1])⟩
  have hspeed : pullbackMetricCoefficients g (F (ψ (φ k))) (γ (1 / 2)) (γ' (1 / 2))
      (γ' (1 / 2)) < (2 * ρ) ^ 2 :=
    (hγ _ hhalf).2.2.2.2.trans_lt (by nlinarith)
  have hloop : F (ψ (φ k)) (γ 0) = F (ψ (φ k)) (γ 1) := by rw [h0, h1, hxy]
  have h01 := DifferentialGeometry.Geometry.Riemannian.Geodesic.eq_of_pullback_geodesic_loop
    g hmetric hVo hFV hinj (γ := γ) (γ' := γ')
    (fun s hs => ⟨hγV s hs, (hγ s hs).2.2.1, (hγ s hs).2.2.2.1⟩) hloop hρ0 hspeed
    (hek _ (hγV _ hhalf).2)
  rw [h0, h1] at h01
  exact h01

/-! ## The primed statement over child B -/

/-- **`PullbackCoincidenceRigidityStatement'` from child B.** `finrank ℝ E = 4` gives a linear
isometry `A : E ≃ ℝ⁴`. The maps `χᵢ ∘ A` on `A⁻¹ Uᵢ` have pulled-back coefficients
`(χᵢ^* gᵢ)(A y)(A ·, A ·)`, which converge in `C²` to `⟪A ·, A ·⟫ = ⟪·, ·⟫`. -/
theorem pullbackCoincidenceRigidity'_of_model
    (hM : PullbackCoincidenceRigidityModelStatement.{u} E) :
    PullbackCoincidenceRigidityStatement'.{u} E := by
  intro hdim _ X t U χ hUo hUK hχ hconv hexp R
  let A : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    ((stdOrthonormalBasis ℝ E).reindex (finCongr hdim)).repr
  let Ac : E →L[ℝ] EuclideanSpace ℝ (Fin 4) := A.toContinuousLinearEquiv
  let P : (EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E (EuclideanSpace ℝ (Fin 4)) ℝ).flip Ac
  let Φ : (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) →L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ) :=
    ((ContinuousLinearMap.compL ℝ E (EuclideanSpace ℝ (Fin 4)) (E →L[ℝ] ℝ)).flip Ac).comp
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) (E →L[ℝ] ℝ) P)
  have hΦ : ∀ B u v, Φ B u v = B (A u) (A v) := fun _ _ _ => rfl
  let δ4 : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := innerSL ℝ
  let δE : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hδ : Φ δ4 = δE := by
    ext u v
    rw [hΦ]
    exact A.inner_map_map u v
  let F : ∀ i, E → (X i).data.M := fun i y => χ i (A y)
  let U' : ℕ → Set E := fun i => A ⁻¹' U i
  have hU'o : ∀ i, IsOpen (U' i) := fun i => (hUo i).preimage A.continuous
  have hU'K : ∀ K : Set E, IsCompact K → ∀ᶠ i in atTop, K ⊆ U' i := fun K hK =>
    (hUK _ (hK.image A.continuous)).mono fun i hi y hy => hi (mem_image_of_mem A hy)
  have hF : ∀ i, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (F i) (U' i) := fun i =>
    (hχ i).comp A.contDiff.contMDiff.contMDiffOn (fun y hy => hy)
  have hb2 : ∀ i, ContDiffOn ℝ 2 (pullbackMetricCoefficients
      ((X i).data.S.base.metric (t i)) (χ i)) (U i) := fun i =>
    (((X i).data.S.base.metric (t i)).contDiffOn_pullback_inner (r := ∞) (s := ∞)
      le_rfl (by simp) (hUo _) (hχ _)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hmf : ∀ i, ∀ y ∈ U' i, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F i) y =
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (χ i) (A y)).comp Ac := by
    intro i y hy
    have hχd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, E) (χ i) (A y) :=
      ((hχ i).contMDiffAt ((hUo i).mem_nhds hy)).mdifferentiableAt (by simp)
    have hAd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) A y :=
      A.toContinuousLinearEquiv.mdifferentiableAt
    have hmA : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) A y = Ac :=
      A.toContinuousLinearEquiv.mfderiv_eq
    have h := mfderiv_comp y hχd hAd
    rw [hmA] at h
    exact h
  have hcoef : ∀ i, ∀ y ∈ U' i, pullbackMetricCoefficients ((X i).data.S.base.metric (t i))
      (F i) y = Φ (pullbackMetricCoefficients ((X i).data.S.base.metric (t i)) (χ i) (A y)) := by
    intro i y hy
    ext u v
    rw [hΦ, pullbackMetricCoefficients_apply, pullbackMetricCoefficients_apply, hmf i y hy]
    rfl
  have hconv' : ∀ K : Set E, IsCompact K → MapCPConvergenceOn K 2
      (fun i => pullbackMetricCoefficients ((X i).data.S.base.metric (t i)) (F i))
      (fun _ => (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)) := by
    intro K hK
    obtain ⟨r, hr⟩ := hK.isBounded.subset_ball (0 : E)
    have hKc : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) r) :=
      isCompact_closedBall _ _
    have hAball : ∀ y ∈ Metric.ball (0 : E) r, A y ∈ Metric.ball 0 r := fun y hy => by
      rwa [mem_ball_zero_iff, A.norm_map, ← mem_ball_zero_iff]
    have hmain : MapCPConvergenceOn K 2
        (fun i y => Φ (pullbackMetricCoefficients ((X i).data.S.base.metric (t i)) (χ i) (A y)))
        (fun _ => δE) := by
      intro ε hε
      have hΦ1 : 0 < ‖Φ‖ + 1 := by positivity
      obtain ⟨k0, hk0⟩ := hconv _ hKc (ε / (‖Φ‖ + 1)) (by positivity)
      obtain ⟨k1, hk1⟩ := eventually_atTop.mp (hUK _ hKc)
      refine ⟨max k0 k1, fun k hk r' hr' y hy => ?_⟩
      have hAy := hAball y (hr hy)
      have hAyU : A y ∈ U k := hk1 k (le_of_max_le_right hk) (Metric.ball_subset_closedBall hAy)
      have hbk : ContDiffAt ℝ 2 (fun z => pullbackMetricCoefficients
          ((X k).data.S.base.metric (t k)) (χ k) z - δ4) (A y) :=
        ((hb2 k).contDiffAt ((hUo k).mem_nhds hAyU)).sub contDiffAt_const
      have heq : (fun z => Φ (pullbackMetricCoefficients ((X k).data.S.base.metric (t k))
          (χ k) (A z)) - δE) =
          Φ ∘ ((fun z => pullbackMetricCoefficients ((X k).data.S.base.metric (t k)) (χ k) z -
            δ4) ∘ A) := by
        funext z
        simp only [Function.comp, map_sub, hδ]
      change ‖iteratedFDeriv ℝ r' (fun z => Φ (pullbackMetricCoefficients
        ((X k).data.S.base.metric (t k)) (χ k) (A z)) - δE) y‖ ≤ ε
      rw [heq]
      have hle := hk0 k (le_of_max_le_left hk) r' hr' (A y) (Metric.ball_subset_closedBall hAy)
      calc ‖iteratedFDeriv ℝ r' (Φ ∘ ((fun z => pullbackMetricCoefficients
            ((X k).data.S.base.metric (t k)) (χ k) z - δ4) ∘ A)) y‖
          ≤ ‖Φ‖ * ‖iteratedFDeriv ℝ r' ((fun z => pullbackMetricCoefficients
            ((X k).data.S.base.metric (t k)) (χ k) z - δ4) ∘ A) y‖ :=
            Φ.norm_iteratedFDeriv_comp_left (hbk.comp y A.contDiff.contDiffAt)
              (by exact_mod_cast hr')
        _ = ‖Φ‖ * mapDerivNorm r' (pullbackMetricCoefficients
            ((X k).data.S.base.metric (t k)) (χ k)) (fun _ => δ4) (A y) := by
            rw [A.norm_iteratedFDeriv_comp_right]
            rfl
        _ ≤ ‖Φ‖ * (ε / (‖Φ‖ + 1)) := by gcongr
        _ ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ hΦ1]
            nlinarith
    refine hmain.congr_eventually Metric.isOpen_ball hr ?_ (fun _ _ => rfl)
    filter_upwards [hUK _ hKc] with i hi y hy
    exact hcoef i y (hi (Metric.ball_subset_closedBall (hAball y hy)))
  have hexp' : ∀ ρ : ℝ, ∀ᶠ i in atTop, ∀ y ∈ Metric.ball (0 : E) ρ,
      InjOn (DifferentialGeometry.Geometry.Riemannian.Exponential.expMap
          ((X i).data.S.base.metric (t i)) (F i y))
        {v | Real.sqrt (((X i).data.S.base.metric (t i)).inner (F i y) v v) < ρ} := fun ρ =>
    (hexp ρ).mono fun i hi y hy =>
      hi (A y) (by rwa [mem_ball_zero_iff, A.norm_map, ← mem_ball_zero_iff])
  filter_upwards [hM X t U' F hU'o hU'K hF hconv' hexp' R] with i hi x hx x' hx' hxx'
  have hs : ∀ z, F i (A.symm z) = χ i z := fun z => by
    change χ i (A (A.symm z)) = χ i z
    rw [A.apply_symm_apply]
  have hm : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) R,
      A.symm z ∈ Metric.ball (0 : E) R := fun z hz => by
    rwa [mem_ball_zero_iff, A.symm.norm_map, ← mem_ball_zero_iff]
  have h := hi (hm x hx) (hm x' hx') (by rw [hs, hs]; exact hxx')
  simpa using congrArg A h

/-! ## The proof -/

/-- **`PullbackCoincidenceRigidityStatement'`** (Bamler III TeX line ~7147, the step
`N = ℝⁿ ⇒ the developing charts are injective`), proved over the transfer to the model space,
G10b and the rescaled LFR09. -/
theorem pullbackCoincidenceRigidity' : PullbackCoincidenceRigidityStatement'.{u} E :=
  pullbackCoincidenceRigidity'_of_model
    (pullbackCoincidenceRigidityModel_of_shortGeodesics rescaledShortGeodesics)

end RicciFlow.Bamler.Structure
