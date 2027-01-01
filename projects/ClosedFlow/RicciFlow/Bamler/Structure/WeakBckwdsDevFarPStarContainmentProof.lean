/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.WeakBckwdsDevFarKernelMassBallSplit
import RicciFlow.Bamler.Transport.ExteriorLocalization
import RicciFlow.Geometry.Metric.DiracMoment
import RicciFlow.Geometry.Flow.RicciFlow.ChartComparisonTime

/-! # (K1-b) `WeakBckwdsDevFarPStarContainmentStatement`, proved

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, line 7285; Bamler I, arXiv:2008.07093v3,
`HK08-arxiv-3.tex`, Corollary `Cor_P_sub_Pvar` (b), proof lines 2085–2106, with
Proposition `Prop_Var_location_Ric_bound`.

Proof, with `T = X.time`, `τ = T - s ∈ [1, 2]`, `q₂ = √(2 Hₙ)`, `N = n²` and
`C = localWorldlineUniformConstant n 1 N 2`, `A'₀ = 4 (3 q₂ + C) + 2`:

1. `|Rm| ≤ 1` gives `|Ric| ≤ N` on `B_s(z, A') × [s, T]`.
2. Chebyshev at an `Hₙ`-centre `c` of `ν = ν_{x,T; s}` (as in (K2)): the ball `B_s(z, A'/4)` of
   mass `4/5 > 1/2` meets `B_s(c, 2q)`, `q = √(Hₙ τ) ≤ q₂`, so
   `W₁^{g_s}(δ_z, ν) = ∫ d_s(z, ·) dν ≤ d_s(z, c) + q < A'/4 + 3 q₂`.
3. `kernel_small_dirac_cost_implies_half_ball` (the additive form of the `P*`-containment, the
   last display of Bamler's proof of Cor 9.6 (b)) with `r = 1`, `R = A'`, `B = A'/4 + 3q₂`,
   `K = N`, duration cap `2`: `B + C < A'/2`, hence `d_s(z, x) < A'/2`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Transport RicciFlow.Bamler.Entropy
open RicciFlow.Bamler.Variance
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- **(K1-b) is proved**: Chebyshev at an `Hₙ`-centre bounds the Dirac transport cost
`W₁^{g_s}(δ_z, ν_{x,T; s}) < A'/4 + 3√(2Hₙ)`, and the additive half-ball localization under
`|Ric| ≤ n²` on `B_s(z, A') × [s, T]` gives `d_s(z, x) < A'/2`. -/
theorem weakBckwdsDevFarPStarContainment :
    WeakBckwdsDevFarPStarContainmentStatement.{u} E := by
  intro hn
  have : NeZero (Module.finrank ℝ E) := ⟨hn.ne'⟩
  set N : ℝ := (Module.finrank ℝ E : ℝ) ^ 2 with hN
  have hN0 : 0 ≤ N := by positivity
  set C : ℝ := localWorldlineUniformConstant (Module.finrank ℝ E) 1 N 2 with hC
  have hC0 : 0 < C := localWorldlineUniformConstant_pos _ one_pos two_pos
  set q₂ : ℝ := Real.sqrt (Hn (Module.finrank ℝ E) * 2) with hq₂
  have hq₂0 : 0 ≤ q₂ := Real.sqrt_nonneg _
  refine ⟨4 * (3 * q₂ + C) + 2, fun A' hA' X hreg s hks hτ x z hcurv hmass => ?_⟩
  have hsT : s < X.time := by linarith [hτ.1]
  have hS := X.data.isSolution
  have hcarrier : Icc X.kernelStart X.time ⊆ X.domain.carrier :=
    hreg.trans X.domain.regular_subset
  have hIoo : Ioo X.kernelStart X.time ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hreg
  have hg : MetricFamilyLocallySmoothOn X.data.S.base.metric X.kernelStart X.time :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg
  -- Step 1: `|Ric| ≤ N` on `B_s(z, A') × [s, T]`.
  have hRic : ∀ s' ∈ Icc s X.time, ∀ y : X.data.M,
      riemannianEDistOf (X.data.S.base.metric s) z y < ENNReal.ofReal (A' * 1) →
        Real.sqrt (normSq0S (X.data.S.base.metric s') y 2 (X.data.S.ricciAt s' y)) ≤
          N / 1 ^ 2 := by
    intro s' hs' y hy
    rw [one_pow, div_one]
    have h3 : Real.sqrt (normSq0S (X.data.S.base.metric s') y 2 (X.data.S.ricciAt s' y)) ≤
        N * Real.sqrt (normSq0S (X.data.S.base.metric s') y 4 (X.data.S.base.rm04 s' y)) :=
      RicciFlow.Geometry.ChartCutoff.sqrt_normSq0S_ricciAt_le_curvDerivNorm
        X.data.S.base.metric X.domain s' y
    have h4 := hcurv s' hs' y (by
      rw [mul_one] at hy
      exact ENNReal.toReal_lt_of_lt_ofReal hy)
    calc _ ≤ _ := h3
      _ ≤ N * 1 := mul_le_mul_of_nonneg_left h4 hN0
      _ = N := mul_one N
  -- Step 2: the Dirac transport cost `W₁^{g_s}(δ_z, ν) < A'/4 + 3 q₂`.
  have : Nonempty X.data.M := ⟨x⟩
  obtain ⟨c, hc⟩ := X.exists_isHnCenter_of_regular hn hreg hks hsT.le x
  let _ : PseudoMetricSpace X.data.M := (X.data.S.base.metric s).toPseudoMetricSpace
  have := X.isKernel.isProbabilityMeasure_conjugate hks hsT.le le_rfl x
  set ν := conjugateKernelMeasure X.data.S.base.metric X.kernel X.time x s with hν
  set q := Real.sqrt (Hn (Module.finrank ℝ E) * (X.time - s)) with hq
  have hqpos : 0 < q := Real.sqrt_pos.2 (mul_pos (Hn_pos _) (by linarith))
  have hqq₂ : q ≤ q₂ :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hτ.2 (Hn_pos _).le)
  have hcd : Continuous (fun w => dist c w) := continuous_const.dist continuous_id
  have hid : Integrable (fun w => dist c w) ν :=
    hcd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzd : Continuous (fun w => dist z w) := continuous_const.dist continuous_id
  have hiz : Integrable (fun w => dist z w) ν :=
    hzd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean : ∫ w, dist c w ∂ν ≤ q := IsHnCenter.mean_distance_le X.isKernel hks le_rfl hc
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := ν)
    (Eventually.of_forall fun w => (dist_nonneg : 0 ≤ dist c w)) hid (2 * q)
  obtain ⟨w, hwz, hwc⟩ : ∃ w, dist z w < A' / 4 ∧ dist c w < 2 * q := by
    by_contra hne
    push Not at hne
    have hsub : {w | weakBckwdsDevDist X s z w < A' / 4} ⊆ {w | 2 * q ≤ dist c w} :=
      fun w hw => hne w hw
    have hle := measureReal_mono (μ := ν) hsub
    nlinarith [mul_pos hqpos (sub_pos.2 ((by norm_num : (1 : ℝ) / 2 < 4 / 5).trans_le
      (hmass.trans hle)))]
  have hzc : dist z c < A' / 4 + 2 * q := by
    have t1 := dist_triangle z w c
    have t2 := dist_comm w c
    linarith
  have hup : ∫ w, dist z w ∂ν ≤ ∫ w, (dist z c + dist c w) ∂ν :=
    integral_mono hiz ((integrable_const _).add hid) fun w => dist_triangle z c w
  rw [integral_add (integrable_const _) hid, integral_const] at hup
  simp only [probReal_univ, smul_eq_mul, one_mul] at hup
  have hcost : (riemannianWassersteinOne (X.data.S.base.metric s)
      (Measure.dirac z).toProbabilityMeasure
      (conjugateKernelProbability X.data.S.base.metric X.kernel X.isKernel hks
        (show X.time ∈ Icc s X.time from ⟨hsT.le, le_rfl⟩).1
        ((show X.time ∈ Icc s X.time from ⟨hsT.le, le_rfl⟩).2.trans le_rfl) x)).toReal <
      (A' / 4 + 3 * q₂) * 1 := by
    rw [riemannianWassersteinOne_dirac_toReal_eq_integral, coe_conjugateKernelProbability]
    change ∫ w, dist z w ∂ν < _
    linarith
  -- Step 3: the additive half-ball localization.
  have hR : (2 : ℝ) ≤ A' := by linarith
  have hthr : A' / 4 + 3 * q₂ +
      localWorldlineUniformConstant (Module.finrank ℝ E) 1 N 2 < A' / 2 := by
    rw [← hC]
    linarith
  have hhalf := kernel_small_dirac_cost_implies_half_ball X.data.S hS one_pos hN0 two_pos hR
    hthr hcarrier hIoo hg hks hsT.le le_rfl (by linarith [hτ.2]) z hRic X.kernel X.isKernel
    X.time ⟨hsT.le, le_rfl⟩ x hcost
  have hsym : weakBckwdsDevDist X s x z = dist z x := dist_comm x z
  rw [hsym]
  change (riemannianEDistOf (X.data.S.base.metric s) z x).toReal < A' / 2
  linarith

end RicciFlow.Bamler.Structure
