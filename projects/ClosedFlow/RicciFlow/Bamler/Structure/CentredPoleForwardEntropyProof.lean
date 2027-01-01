/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatLimitAdapterChildren
import RicciFlow.Bamler.Structure.ClosedUnitSourceRegularPole
import RicciFlow.Bamler.Entropy.NashRicci
import RicciFlow.Bamler.Entropy.NashDoubling
import RicciFlow.Bamler.Transport.KernelLocation
import RicciFlow.Bamler.Transport.UniformWorldline
import RicciFlow.Bamler.Regularity.CurvatureRadiusNorm
import RicciFlow.Analysis.Heat.Evolving.KernelOverlapUniqueness
import RicciFlow.Analysis.Heat.Evolving.KernelRestriction
import RicciFlow.Analysis.Heat.Evolving.TransportDistance
import RicciFlow.Geometry.Metric.WassersteinMoments
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonTime
import RicciFlow.Geometry.Curvature.Metric.NormConversion
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.ScalarLowerBound

/-! # The entropy floor at the forward pole

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, TeX line 7102, using Bamler I,
arXiv:2008.07093, Corollary 5.11 (`pointedNashEntropy_comparison`) and Proposition 9.5
(the uniform worldline bound `kernel_worldline_moment_le_uniform`, whose curvature ball sits at
an arbitrary time of the slab). This proves `CentredPoleForwardEntropyStatement`.

Write `σ = T - 1/2`. On the regular-slab kernel `X.atRegularPole s (T + 1/2)` (which agrees with
the supplied kernel on `[s, T]`):

* monotonicity in the scale gives `𝒩_σ(p, T) ≥ 𝒩_s(p, T) ≥ -A`;
* the common-slice comparison at the reference `σ` and slice `T` gives
  `𝒩_σ(p, T) - 𝒩_σ(p, T + 1/2) ≤ √(4 + 4/(2(σ - s))) · d_{W₁}^{T}(δ_p, ν_{p,T+1/2;T}) + 2 log 2`,
  with the scalar bound `R(σ) ≥ -n/(2(σ - s))`; the factor is at most `3`;
* the two-sided `r_Rm(p, T) ≥ 1` gives `|Rm| ≤ (4/3)²`, hence `|Ric| ≤ 256/9`, on
  `B_T(p, 3/4) × [T, T + 1/2]`, and the uniform worldline estimate (ball at time `T`) bounds
  `d_{W₁}^{T}(ν_{p,T+1/2;T}, δ_p)` by `localWorldlineUniformConstant 4 (3/4) (256/9) (1/2)`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- The comparison factor is at most three once the reference gap to the slab start exceeds
`1/2`. -/
private theorem forward_factor_le_three {n b : ℝ} (T : ℝ) (hn : n = 4) (hb : 1 / 2 ≤ b) :
    Real.sqrt (n / (2 * (T - (T - 1 / 2))) - -n / (2 * b)) ≤ 3 := by
  rw [show T - (T - 1 / 2) = (1 / 2 : ℝ) by ring]
  rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
  apply Real.sqrt_le_sqrt
  subst hn
  have h2 : 4 / (2 * b) ≤ 4 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  rw [neg_div]
  norm_num
  linarith

/-- **`CentredPoleForwardEntropyStatement`** (Bamler III TeX line 7102; Bamler I Corollary 5.11
and Proposition 9.5): the entropy floor at `(p, T)` moves to `(p, T + 1/2)` at scale `1`, with
the universal loss `3 · localWorldlineUniformConstant 4 (3/4) (256/9) (1/2) + 2 log 2`. -/
theorem centredPoleForwardEntropy : CentredPoleForwardEntropyStatement.{u} E := by
  intro _ hdim
  refine ⟨3 * (Transport.localWorldlineUniformConstant 4 (3 / 4) (256 / 9) (1 / 2) * 1) +
    2 * Real.log 2, ?_⟩
  intro X p s T A hsT hJ hks hsT100 hreg hTX hN hcurv
  have hn : 0 < Module.finrank ℝ E := by omega
  have hn4 : (Module.finrank ℝ E : ℝ) = 4 := by rw [hdim]; norm_num
  rw [show T + 1 / 2 - 1 = T - 1 / 2 by ring]
  -- the regular slab `[s, T + 1/2]` and its kernel
  set X' := X.atRegularPole s (T + 1 / 2) hsT hJ with hX'
  have hK : IsEvolvingHeatKernel X.data.S.family.metric s (T + 1 / 2) X'.kernel := X'.isKernel
  have hg := X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hJ
  have hflow : Ioo s (T + 1 / 2) ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hJ
  have hcar : Icc s (T + 1 / 2) ⊆ X.domain.carrier := hJ.trans X.domain.regular_subset
  have hTX' : T + 1 / 2 ≤ X.time := by linarith
  -- transfer of the entropy hypothesis to the regular-slab kernel
  have hN' : -A ≤ pointedNashEntropy X.data.S.family.metric X'.kernel s T p := by
    have h := pointedNashEntropy_eq_of_kernel_row_eq (X.data.S.base.metric) fun y =>
      X.atRegularPole_kernel_eq s (T + 1 / 2) hsT hJ hks hTX' (t := T) le_rfl (by linarith)
        (by linarith) p y
    exact h ▸ hN
  -- monotonicity in the scale at the pole `T`
  have hm := pointedNashEntropy_antitoneOn_scale X.data.S X.data.isSolution hK hg
    (by linarith : T ≤ T + 1 / 2) (fun t ht => hflow ⟨ht.1, by linarith [ht.2]⟩)
    (fun t ht => hcar ⟨ht.1, by linarith [ht.2]⟩) hn p
  have hmono := hm (show (1 / 2 : ℝ) ∈ Ioc 0 (T - s) from ⟨by norm_num, by linarith⟩)
    (show T - s ∈ Ioc 0 (T - s) from ⟨by linarith, le_rfl⟩) (by linarith)
  simp only [sub_sub_cancel] at hmono
  -- the scalar lower bound at the reference `σ = T - 1/2`
  have hsσ : s < T - 1 / 2 := by linarith
  have hR (y : X.data.M) : -(Module.finrank ℝ E : ℝ) / (2 * (T - 1 / 2 - s)) ≤
      metricScalarAt (X.data.S.family.metric (T - 1 / 2)) y :=
    scalar_curvature_ge_neg_dim_div_two_time_of_complete X.data.S X.data.isSolution hsσ
      (fun t ht => hcar ⟨ht.1, by linarith [ht.2]⟩)
      (fun t ht => hflow ⟨ht.1, by linarith [ht.2]⟩)
      (fun t _ => RiemannianMetricComplete.of_compact _) y
  -- the common-slice comparison: `t₁ = T`, `t₂ = T + 1/2`, slice `T`
  have hcomp := pointedNashEntropy_comparison X.data.S X.data.isSolution hK hg hflow hcar
    hsσ.le (by linarith : T - 1 / 2 < T) le_rfl (by linarith : T ≤ T + 1 / 2)
    (by linarith : T ≤ T + 1 / 2) le_rfl hn _ hR p p
  have hself : conjugateKernelProbability X.data.S.family.metric X'.kernel hK
      (hsσ.le.trans (by linarith : T - 1 / 2 ≤ T)) le_rfl (by linarith : T ≤ T + 1 / 2) p =
      (Measure.dirac p).toProbabilityMeasure :=
    conjugateKernelProbability_self _ _ hK _ _ p
  rw [hself] at hcomp
  have hlog : (T + 1 / 2 - (T - 1 / 2)) / (T - (T - 1 / 2)) = 2 := by ring
  rw [hlog, hn4] at hcomp
  -- the uniform worldline estimate on `[T, T + 1/2]`, curvature ball at time `T`
  have hsT' : s ≤ T := by linarith
  have hRic : ∀ t ∈ Icc T (T + 1 / 2), ∀ y : X.data.M,
      riemannianEDistOf (X.data.S.base.metric T) p y < ENNReal.ofReal (3 / 4 * 1) →
        Real.sqrt (normSq0S (X.data.S.base.metric t) y 2 (X.data.S.ricciAt t y)) ≤
          256 / 9 / 1 ^ 2 := by
    intro t ht y hy
    have hRm := RicciFlow.Bamler.Regularity.riemann_norm_le_of_curvatureRadius_lower_bound
      X.data.S one_pos hcurv (show (3 / 4 : ℝ) ∈ Ioo 0 1 by norm_num)
      (hcar ⟨hsT'.trans ht.1, ht.2⟩) ⟨by linarith [ht.1], by linarith [ht.2]⟩ (y := y)
      (by rw [mul_one] at hy; exact hy)
    have hRc := RicciFlow.Geometry.ChartCutoff.sqrt_normSq0S_ricciAt_le_curvDerivNorm
      X.data.S.base.metric X.domain t y
    rw [RicciFlow.Geometry.Curvature.curvDerivNorm_zero_eq_sqrt_normSq] at hRc
    have hfin : ((Module.finrank ℝ E : ℝ)) ^ 2 = 16 := by rw [hn4]; norm_num
    rw [hfin] at hRc
    calc Real.sqrt (normSq0S (X.data.S.base.metric t) y 2 (X.data.S.ricciAt t y))
        ≤ 16 * Real.sqrt (normSq0S (X.data.S.base.metric t) y 4
          (metricRm04At (X.data.S.base.metric t) y)) := hRc
      _ ≤ 16 * (3 / 4 : ℝ)⁻¹ ^ 2 := by gcongr
      _ = 256 / 9 / 1 ^ 2 := by norm_num
  have hW := Transport.kernel_worldline_moment_le_uniform X.data.S X.data.isSolution
    (a₀ := s) (b₀ := T + 1 / 2) (a := T) (b := T + 1 / 2) (t₀ := T) one_pos
    (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (0 : ℝ) ≤ 256 / 9)
    (by norm_num : (0 : ℝ) < 1 / 2) hcar hflow hg hsT' le_rfl
    ⟨le_rfl, by linarith⟩ (by norm_num) p hRic X'.kernel hK (T + 1 / 2)
    ⟨by linarith, le_rfl⟩
  rw [hdim] at hW
  -- assembly
  have hfac := forward_factor_le_three (n := 4) T rfl (show 1 / 2 ≤ T - 1 / 2 - s by linarith)
  set W := (riemannianWassersteinOne (X.data.S.base.metric T)
      (conjugateKernelProbability X.data.S.base.metric X'.kernel hK hsT'
        (by linarith : T ≤ T + 1 / 2) le_rfl p)
      (Measure.dirac p).toProbabilityMeasure).toReal with hWdef
  have hW0 : 0 ≤ W := ENNReal.toReal_nonneg
  change pointedNashEntropy X.data.S.family.metric X'.kernel (T - 1 / 2) T p -
      pointedNashEntropy X.data.S.family.metric X'.kernel (T - 1 / 2) (T + 1 / 2) p ≤
    Real.sqrt (4 / (2 * (T - (T - 1 / 2))) - -4 / (2 * (T - 1 / 2 - s))) *
      (riemannianWassersteinOne (X.data.S.base.metric T) (Measure.dirac p).toProbabilityMeasure
        (conjugateKernelProbability X.data.S.base.metric X'.kernel hK hsT'
          (by linarith : T ≤ T + 1 / 2) le_rfl p)).toReal + 4 / 2 * Real.log 2 at hcomp
  rw [riemannianWassersteinOne_comm] at hcomp
  have hprod : Real.sqrt (4 / (2 * (T - (T - 1 / 2))) - -4 / (2 * (T - 1 / 2 - s))) * W ≤
      3 * W :=
    mul_le_mul_of_nonneg_right hfac hW0
  change -(A + (3 * (Transport.localWorldlineUniformConstant 4 (3 / 4) (256 / 9) (1 / 2) * 1) +
    2 * Real.log 2)) ≤ pointedNashEntropy X.data.S.family.metric X'.kernel (T - 1 / 2)
      (T + 1 / 2) p
  linarith

end RicciFlow.Bamler.Structure
