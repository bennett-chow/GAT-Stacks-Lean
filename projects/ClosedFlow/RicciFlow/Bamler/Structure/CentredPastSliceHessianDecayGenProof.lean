/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastLinearCoordinatesGenSplit
import RicciFlow.Bamler.Structure.CentredForwardJointJetBoundsGenProof
import RicciFlow.Bamler.Structure.HLimGenChartsInitialGeometry
import RicciFlow.Bamler.Structure.HLimGenKernelFloorProof
import RicciFlow.Bamler.Structure.HLimGenJetComparison
import RicciFlow.Bamler.Structure.CentredFlatCoreSplittingL2Proof

/-! # Hessian decay at the past slice, in dimension `n` (child A2b)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7128–7135), with `Prop_properties_splitting_map`. Job J77.

This file proves child A2b of `CentredPastLinearCoordinatesGenSplit.lean`,
`CentredPastSliceHessianDecayStatementGen E n`, for every `n`: `centredPastSliceHessianDecayGen`.
It ports the `n = 4` chain

* `centredSplittingChartL2Decay_of_children'` (`CentredChartJetComparisonPrime.lean:108`),
  Hessian half: here `centredSplittingChartHessianL2DecayGen`, over the proved Gen children
  `centredChartKernelFloorGen` and `centredChartJetComparisonGen'`, with the row estimates
  `row_conjugate_estimatesGen` (`k` coordinates) and the chart ellipticity
  `eventually_chart_ellipticGen`;
* `centredPastSliceHessianL2Decay_of_splittingL2` (`CentredFlatCoreSplittingL2.lean:481`) and
  `centredPastSliceHessianDecay_of_children` (`CentredFlatCoreHessianDecayProof.lean:170`),
  merged: the uniform decay at the slice is read off directly
  (`eventually_spatialHessian_leGen`), without passing through the slice `L²` norm.

The jet bounds come from `centredForwardJointJetBoundsGen` (J59) on the two-sided window given
by `forwardFlatChartsGen`. `WorkingAssumptionStatement E 2` is not used; `2 ≤ n` is used by
`forwardFlatChartsGen` and the kernel floor.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Manifold.ChartKernelTransfer RicciFlow.Analysis.Heat.ParabolicInterior
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace RicciFlow.Analysis

/-- Membership in a ball of `ℝ × V`, for any normed group `V`. -/
theorem abs_norm_lt_of_mem_ball_prodGen {V : Type*} [NormedAddCommGroup V] {x y : ℝ × V}
    {ρ : ℝ} (h : y ∈ ball x ρ) : |y.1 - x.1| < ρ ∧ ‖y.2 - x.2‖ < ρ := by
  rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm] at h
  exact h

/-- **Uniform decay of the spatial Hessian from space-time `L²` decay** (joint `C³` bounds), on
`ℝ × ℝⁿ`. Port of `eventually_spatialHessian_le` (`E4 ↦ ℝⁿ`). -/
theorem eventually_spatialHessian_leGen {n : ℕ}
    {F : ℕ → ℝ × EuclideanSpace ℝ (Fin n) → ℝ} {O Q W K S : Set (ℝ × EuclideanSpace ℝ (Fin n))}
    {ρ₀ C : ℝ} (hO : IsOpen O) (hWO : W ⊆ O) (hWQ : W ⊆ Q) (hWm : MeasurableSet W)
    (hWS : W ⊆ S) (hρ₀ : 0 < ρ₀) (hKW : ∀ x ∈ K, ball x ρ₀ ⊆ W)
    (hsm : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (F i) O)
    (hC : ∀ᶠ i in atTop, ∀ q ∈ Q, ‖iteratedFDeriv ℝ 3 (F i) q‖ ≤ C)
    (hL2 : Tendsto (fun i => ∫⁻ q in S,
      ENNReal.ofReal (‖iteratedFDeriv ℝ 2 (fun x => F i (q.1, x)) q.2‖ ^ 2)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ i in atTop, ∀ q ∈ K, ‖spatialHessian (F i) q‖ ≤ ε := by
  have : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin n))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hat : ∀ᶠ i in atTop, ∀ q ∈ W, ContDiffAt ℝ ∞ (F i) q := by
    filter_upwards [hsm] with i hi q hq
    exact hi.contDiffAt (hO.mem_nhds (hWO hq))
  refine eventually_norm_le_of_lintegral_sq_thick volume (L := C) hρ₀ hKW ?_ ?_ ?_ hε
  · filter_upwards [hat] with i hi q hq
    exact (spatialHessian_fderiv_le (hi q hq)).1
  · filter_upwards [hat, hC] with i hi hCi q hq
    exact (spatialHessian_fderiv_le (hi q hq)).2.trans (hCi q (hWQ hq))
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL2
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hat] with i hi
    calc ∫⁻ q in W, ENNReal.ofReal (‖spatialHessian (F i) q‖ ^ 2)
        = ∫⁻ q in W, ENNReal.ofReal (‖iteratedFDeriv ℝ 2 (fun x => F i (q.1, x)) q.2‖ ^ 2) := by
          refine setLIntegral_congr_fun hWm fun q hq => ?_
          rw [Calculus.iteratedFDeriv_slice_eq (F i) q.1 q.2 2
            ((hi q hq).of_le (natCast_lt_infty_smooth 2).le)]
          rfl
      _ ≤ _ := lintegral_mono_set hWS

end RicciFlow.Analysis

universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

open RicciFlow.Analysis

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private local instance (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-! ## Ellipticity of the charts from `ℝⁿ` -/

omit [FiniteDimensional ℝ E] in
/-- The chart metric family is bilinear in the two vector slots (charts from `ℝⁿ`). -/
private theorem chartMetricFamily_smulHD {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (s : ℝ) (Φ : EuclideanSpace ℝ (Fin n) → M) (σ : ℝ) (z v w : EuclideanSpace ℝ (Fin n))
    (a b : ℝ) :
    chartMetricFamily g s Φ (σ, z, a • v, b • w) =
      a * b * chartMetricFamily g s Φ (σ, z, v, w) := by
  have hD (r : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
      mfderiv (𝓡 n) 𝓘(ℝ, E) Φ z (r • x) = r • mfderiv (𝓡 n) 𝓘(ℝ, E) Φ z x :=
    (mfderiv (𝓡 n) 𝓘(ℝ, E) Φ z).map_smul r x
  simp only [chartMetricFamily]
  rw [hD, hD]
  simp [map_smul]
  ring

/-- **Ellipticity `1/2` of the pulled-back metrics** from flat window convergence, for charts
from `ℝⁿ` (port of `eventually_chart_elliptic`). -/
theorem eventually_chart_ellipticGen {n : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E} {S : ℕ → ℝ}
    {χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X i).data.M} {a b : ℝ}
    (hflat : FlatWindowConvergesGen X n S χ a b) (R : ℝ) :
    ∀ᶠ i in atTop, ∀ σ ∈ Icc a b, ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      ∀ v : EuclideanSpace ℝ (Fin n),
      1 / 2 * ‖v‖ ^ 2 ≤ ((X i).data.S.base.metric (S i + σ)).inner (χ i x)
        (mfderiv (𝓡 n) 𝓘(ℝ, E) (χ i) x v) (mfderiv (𝓡 n) 𝓘(ℝ, E) (χ i) x v) := by
  obtain ⟨k0, hk0⟩ := hflat (closedBall 0 R) (isCompact_closedBall 0 R) 0 (1 / 2)
    (by norm_num)
  filter_upwards [eventually_ge_atTop k0] with i hi σ hσ x hx v
  change 1 / 2 * ‖v‖ ^ 2 ≤ chartMetricFamily (X i).data.S.base.metric (S i) (χ i) (σ, x, v, v)
  by_cases hv : v = 0
  · subst hv
    have h0 := chartMetricFamily_smulHD (X i).data.S.base.metric (S i) (χ i) σ x 0 0 0 0
    rw [smul_zero, zero_mul, zero_mul] at h0
    rw [h0, norm_zero]
    norm_num
  · have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set w := ‖v‖⁻¹ • v with hw
    have hwn : ‖w‖ = 1 := by
      rw [hw, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have hvw : ‖v‖ • w = v := by rw [hw, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    have hs := chartMetricFamily_smulHD (X i).data.S.base.metric (S i) (χ i) σ x w w ‖v‖ ‖v‖
    rw [hvw] at hs
    have hmem : ((σ, x, w, w) : ℝ × EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n)) ∈ Icc a b ×ˢ (closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ
          (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ
            closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :=
      ⟨hσ, hx, mem_closedBall_zero_iff.mpr hwn.le, mem_closedBall_zero_iff.mpr hwn.le⟩
    have hd : |chartMetricFamily (X i).data.S.base.metric (S i) (χ i) (σ, x, w, w) -
        inner ℝ w w| ≤ 1 / 2 := by
      have h := hk0 i hi 0 le_rfl _ hmem
      rw [mapDerivNorm, norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
      exact h
    have hin : inner ℝ w w = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hwn, one_pow]
    rw [hin] at hd
    rw [hs]
    have hlo := (abs_le.1 hd).1
    nlinarith [sq_nonneg ‖v‖]

/-! ## Conjugate estimates of one row with `k` coordinates -/

/-- **The conjugate estimates of one row, `k` coordinates** (port of `row_conjugate_estimates`,
whose proof never uses `k = 2`) (Prop 12.21 at the doubled tolerance `2δ` and a
fixed tolerance `ε₀ ≤ 1/16`). With `g` the row metric and `ν_s` the conjugate measure of the
supplied kernel based at `(P, T)`, on the window `[T - 1/8, T - ε₀]`:

* the space-time Hessian energy of each coordinate is at most `4 δ / ε₀`;
* at every time `ν_s` is a probability measure, the coordinates are smooth, the Hessian norms
  and Gram entries are continuous, and every Gram error has `∫ e² dν_s ≤ √(18 δ/ε₀) 3^{1/ε₀}`.
-/
theorem row_conjugate_estimatesGen (X : ClosedUnitRicciSource.{u} E) {T δ ε₀ : ℝ} (P : X.data.M)
    {k : ℕ} (Y : Fin k → ℝ → X.data.M → ℝ) (hδ : 0 < δ) (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1 / 16)
    (hδε : 2 * δ ≤ ε₀ ^ 2 / 32)
    (hreg : Icc (splittingStart T δ 1) (T + 100) ⊆ X.domain.regular)
    (hks : X.kernelStart ≤ splittingStart T δ 1) (hXt : T + 100 ≤ X.time)
    (hsplit : IsStrongSplittingMap X.data.S.base.metric X.kernel T δ 1 P Y) :
    (∀ j : Fin k, ∫⁻ s in Icc (T - 1 / 8) (T - ε₀), ∫⁻ x, ENNReal.ofReal
        (normSq0S (X.data.S.base.metric s) x 2 (hessTensorAt (X.data.S.base.metric s) (Y j s) x))
        ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T P s ≤
      ENNReal.ofReal (2 * (2 * δ) / ε₀)) ∧
    ∀ s ∈ Icc (T - 1 / 8) (T - ε₀),
      IsProbabilityMeasure (conjugateKernelMeasure X.data.S.base.metric X.kernel T P s) ∧
      (∀ j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (Y j s)) ∧
      (∀ j, Continuous fun x => normSq0S (X.data.S.base.metric s) x 2
        (hessTensorAt (X.data.S.base.metric s) (Y j s) x)) ∧
      (∀ a b, Continuous fun x => (X.data.S.base.metric s).inner x
        (gradientFun (X.data.S.base.metric s) (Y a s) x)
        (gradientFun (X.data.S.base.metric s) (Y b s) x)) ∧
      (∀ a b, ∫ x, ((X.data.S.base.metric s).inner x
        (gradientFun (X.data.S.base.metric s) (Y a s) x)
        (gradientFun (X.data.S.base.metric s) (Y b s) x) - if a = b then 1 else 0) ^ 2
          ∂conjugateKernelMeasure X.data.S.base.metric X.kernel T P s ≤
        Real.sqrt (9 * (2 * δ) / ε₀) * (3 : ℝ) ^ ε₀⁻¹) := by
  set g := X.data.S.base.metric with hgdef
  have hδ2 : 0 < 2 * δ := by positivity
  have hε2 : ε₀ ^ 2 / 32 ≤ ε₀ / 32 := by
    have : ε₀ ^ 2 ≤ ε₀ := by nlinarith
    linarith
  have hδε' : 2 * δ ≤ ε₀ / 32 := hδε.trans hε2
  have hinv : (2 * δ)⁻¹ < δ⁻¹ := inv_strictAnti₀ hδ (by linarith)
  have hinvε : ε₀⁻¹ ≤ (2 * δ)⁻¹ := inv_anti₀ hδ2 (by linarith)
  have h16 : (16 : ℝ) ≤ ε₀⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε₀]
    linarith
  have hpos2 : 0 < (2 * δ)⁻¹ := inv_pos.mpr hδ2
  set c' := splittingStart T δ 1 with hc'
  set c := splittingStart T (2 * δ) 1 with hc
  set s₀ := splittingStart T ε₀ 1 with hs₀
  set s₁ := splittingEnd T ε₀ 1 with hs₁
  simp only [splittingStart, splittingEnd, one_pow, mul_one] at hc' hc hs₀ hs₁
  have hc'c : c' < c := by rw [hc', hc]; linarith
  have hcT : c < T := by rw [hc]; linarith
  have hcs₀ : c ≤ s₀ := by rw [hc, hs₀]; linarith
  have hs₀₁ : s₀ < s₁ := by rw [hs₀, hs₁]; linarith
  have hs₁T : s₁ < T := by rw [hs₁]; linarith
  have hend : splittingEnd T (2 * δ) 1 = T - 2 * δ := by
    simp only [splittingEnd, one_pow, mul_one]
  have hs₁e : s₁ ≤ splittingEnd T (2 * δ) 1 := by rw [hend, hs₁]; linarith
  have hregc' : Icc c' T ⊆ X.domain.regular :=
    (Icc_subset_Icc le_rfl (by linarith)).trans hreg
  have hregc : Icc c T ⊆ X.domain.regular := (Icc_subset_Icc hc'c.le le_rfl).trans hregc'
  have hgc' : MetricFamilyLocallySmoothOn g c' T :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hregc'
  have hgc : MetricFamilyLocallySmoothOn g c T :=
    X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hregc
  have hK : IsEvolvingHeatKernel g c T X.kernel :=
    X.isKernel.restrict_of_collar hgc' hks hc'c hcT (by linarith)
  have hsp : IsStrongSplittingMap g X.kernel T (2 * δ) 1 P Y := hsplit.mono hδ (by linarith)
  have hband : Icc c (splittingEnd T (2 * δ) 1) ⊆ Icc c T :=
    Icc_subset_Icc le_rfl (by rw [hend]; linarith)
  have hflowB : Ioo c (splittingEnd T (2 * δ) 1) ⊆ X.domain.regular :=
    Ioo_subset_Icc_self.trans (hband.trans hregc)
  have hflowT : Ioo c T ⊆ X.domain.regular := Ioo_subset_Icc_self.trans hregc
  have hcarrier : Icc c (splittingEnd T (2 * δ) 1) ⊆ X.domain.carrier :=
    hband.trans (hregc.trans X.domain.regular_subset)
  have hε : ε₀ ∈ Ioo (0 : ℝ) 1 := ⟨hε₀, by linarith⟩
  have hW : Icc s₀ s₁ ⊆ Icc c T := Icc_subset_Icc hcs₀ hs₁T.le
  have hWb : Icc s₀ s₁ ⊆ Icc c (splittingEnd T (2 * δ) 1) := Icc_subset_Icc hcs₀ hs₁e
  have hwin : Icc (T - 1 / 8) (T - ε₀) ⊆ Icc s₀ s₁ :=
    Icc_subset_Icc (by rw [hs₀]; linarith) (by rw [hs₁])
  have hmetric : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × X.data.M => (⟨p.2, (g p.1).inner p.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ)))
      (Icc s₀ s₁ ×ˢ univ) := hgc.contMDiffOn.mono (prod_mono hW Subset.rfl)
  have hgm := X.data.isSolution.smoothMetric.metricTensor_cont.mono
    (hW.trans (hregc.trans X.domain.regular_subset))
  have hY : ∀ j, ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (Y j))
      (Icc s₀ s₁ ×ˢ univ) := fun j => (hsp.smooth j).mono (prod_mono hWb Subset.rfl)
  have hHc : ∀ j, ContinuousOn (fun z : ℝ × X.data.M => normSq0S (g z.1) z.2 2
      (hessTensorAt (g z.1) (Y j z.1) z.2)) (Icc s₀ s₁ ×ˢ univ) := fun j =>
    hessTensorAt_normSq_family_continuousOn g (uniqueDiffOn_Icc hs₀₁) hmetric hgm (Y j) (hY j)
  have hGc : ∀ a b, ContinuousOn (fun z : ℝ × X.data.M => (g z.1).inner z.2
      (gradientFun (g z.1) (Y a z.1) z.2) (gradientFun (g z.1) (Y b z.1) z.2))
      (Icc s₀ s₁ ×ˢ univ) := fun a b =>
    gradient_inner_continuousOn_family g hmetric (Y a) (Y b) (hY a) (hY b)
  have hslice : ∀ {F : ℝ × X.data.M → ℝ}, ContinuousOn F (Icc s₀ s₁ ×ˢ univ) →
      ∀ s ∈ Icc s₀ s₁, Continuous fun x => F (s, x) := fun hF s hs =>
    hF.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨hs, mem_univ _⟩
  refine ⟨fun j => ?_, fun s hs => ⟨?_, fun j => ?_, fun j => hslice (hHc j) s (hwin hs),
    fun a b => hslice (hGc a b) s (hwin hs), fun a b => ?_⟩⟩
  · have hh := hsp.hessian_energy_le_on_epsilon_band X.data.isSolution hK hgc le_rfl le_rfl
      hflowB hcarrier hδ2 hε (by linarith) one_pos j
    refine lintegral_window_le_of_integral hs₀₁.le
      (fun t ht => ⟨by rw [hs₀] at *; linarith [ht.1], (hwin ht).2⟩) measurableSet_Icc
      (fun t ht => hK.isProbabilityMeasure_conjugate (hW ht).1 (hW ht).2 le_rfl P)
      (fun s x => normSq0S (g s) x 2 (hessTensorAt (g s) (Y j s) x))
      (fun s x => normSq0S (g s) x 2 (hessTensorAt (g s) (Y j s) x)) (hHc j)
      (fun _ _ => normSq0S_nonneg _ _ _ _) (fun _ _ => le_rfl)
      ((hK.continuousOn_conjugate_moving_integral hgc hcT le_rfl P hW
        (fun s x => normSq0S (g s) x 2 (hessTensorAt (g s) (Y j s) x)) (hHc j)).integrableOn_Icc)
      hh
  · exact hK.isProbabilityMeasure_conjugate (hW (hwin hs)).1 (hW (hwin hs)).2 le_rfl P
  · exact splitting_component_contMDiff (hsp.smooth j) (hWb (hwin hs))
  · have h2 : (2 : ℝ) ∈ Icc (1 : ℝ) ε₀⁻¹ := ⟨by norm_num, by linarith⟩
    have h := hsp.gram_rpow_integral_le_on_epsilon_band X.data.isSolution hK hgc le_rfl le_rfl
      hflowT hcarrier hδ2 hε (by linarith) one_pos (hwin hs) h2 a b
    refine le_of_eq_of_le (integral_congr_ae (Eventually.of_forall fun x => ?_)) h
    simp only [Real.rpow_two, sq_abs, hgdef]


/-! ## The space-time chart `L²` decay of the Hessians (Gen) -/

variable (E) in
/-- **Space-time chart `L²` decay of the splitting Hessians, in dimension `n`** (Hessian half of
`CentredSplittingChartL2DecayStatement`, `Prop_properties_splitting_map`, TeX lines
7128–7135). Rows `CentredSplitRowsGen n Φ` (any floor pack), centred charts from `ℝⁿ` with flat
convergence on `[-1/8, 1/8]`. For every `η > 0`, radius `R` and `j`, with
`Yᵢ(σ, x) = Bᵢ (yᵢ - yᵢ(pᵢ, sᵢ))(sᵢ + σ, χᵢ x)`, the Lebesgue integral over
`[-1/8, -η] × B(0, R)` of `‖D²ₓ Yⱼ‖²` tends to `0`. Proved below
(`centredSplittingChartHessianL2DecayGen`). -/
def CentredSplittingChartHessianL2DecayStatementGen (n : ℕ)
    (Φ : FiberFloorPack.{u} E (n - 2)) : Prop :=
  Module.finrank ℝ E = n → 2 ≤ n →
  ∀ (A : ℝ) (X : ℕ → ClosedUnitRicciSource.{u} E)
    (y : ∀ i, Fin (n - 2) → ℝ → (X i).data.M → ℝ) (s : ℕ → ℝ) (p : ∀ i, (X i).data.M)
    (B : ℕ → Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ) (δ D : ℕ → ℝ),
  CentredSplitRowsGen n Φ A X y s p B δ D →
  ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (U : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X (φ i)).data.M),
  CentredChartsRegularGen (fun i => X (φ i)) n (fun i => p (φ i)) U χ →
  FlatWindowConvergesGen (fun i => X (φ i)) n (fun i => s (φ i)) χ (-1 / 8) (1 / 8) →
    ∀ (η R : ℝ), 0 < η → ∀ j : Fin (n - 2),
      Tendsto (fun i => ∫⁻ q in Icc (-1 / 8 : ℝ) (-η) ×ˢ
          ball (0 : EuclideanSpace ℝ (Fin n)) R,
        ENNReal.ofReal (‖iteratedFDeriv ℝ 2
          (fun x => forwardChartCoordGen B y s p φ χ i j (q.1, x)) q.2‖ ^ 2))
        atTop (𝓝 0)

/-- **`CentredSplittingChartHessianL2DecayStatementGen`, proved** (every `n`, every floor
pack). The Hessian half of the proof of `centredSplittingChartL2Decay_of_children'`, over the
proved Gen kernel floor `centredChartKernelFloorGen` and jet comparison
`centredChartJetComparisonGen'`: the chart transfer bounds the chart integral at each time by
the conjugate integral, which the row estimates bound by `C δᵢ / η' + εᵢ (2 + bᵢ)`. -/
theorem centredSplittingChartHessianL2DecayGen (n : ℕ) (Φ : FiberFloorPack.{u} E (n - 2)) :
    CentredSplittingChartHessianL2DecayStatementGen.{u} E n Φ := by
  intro hdim hn A X y s p B δ D hrows φ hφ U χ hch hflat η R hη j
  have hδ0 := hrows.tol_pos
  have hδ := hrows.tol_tendsto
  have hδ1 := hrows.tol_le
  have hreg := hrows.regular
  have hks := hrows.kernel_start
  have hXt := hrows.pole_after
  have hsplit := hrows.split
  set η' : ℝ := min η (1 / 16) with hη'def
  have hη' : 0 < η' := lt_min hη (by norm_num)
  have hη'1 : η' ≤ 1 / 16 := min_le_right _ _
  set W : Set ℝ := Icc (-1 / 8 : ℝ) (-η') with hWdef
  have hWsub : Icc (-1 / 8 : ℝ) (-η) ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) R ⊆
      W ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) R :=
    prod_mono (Icc_subset_Icc le_rfl (neg_le_neg (min_le_left _ _))) Subset.rfl
  have hvolW : volume W ≤ ENNReal.ofReal (1 / 8) := by
    rw [hWdef, Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  -- the two children
  obtain ⟨c₀, hc₀, hfl⟩ := centredChartKernelFloorGen n hdim hn A X s p δ hδ0 hδ hδ1 hreg hks
    hXt hrows.entropy_lower hrows.centre_radius φ hφ U χ hch hflat η' R hη'
  have hreg1 : ∀ i, Icc (s (φ i) - 1) (s (φ i) + 1) ⊆ (X (φ i)).domain.regular := by
    intro i
    have hs := splittingStart_le_sub_hundred (T := s (φ i)) (hδ0 (φ i)) (hδ1 (φ i))
    exact (Icc_subset_Icc (by linarith) (by linarith)).trans (hreg (φ i))
  obtain ⟨C, hC, ε, hε0, hεt, hjt⟩ := centredChartJetComparisonGen' n hdim (fun i => X (φ i))
    (fun i => s (φ i)) (fun i => p (φ i)) U χ hreg1 hch hflat R
  have hell := eventually_chart_ellipticGen hflat R
  have hδφ : Tendsto (fun i => δ (φ i)) atTop (𝓝 0) := hδ.comp hφ.tendsto_atTop
  have hsmall : ∀ᶠ i in atTop, 2 * δ (φ i) ≤ η' ^ 2 / 32 := by
    filter_upwards [hδφ.eventually (eventually_le_nhds (by positivity : (0 : ℝ) < η' ^ 2 / 64))]
      with i hi
    linarith
  -- the chart transfer
  set Cst : ℝ≥0∞ := chartAreaConst E (1 / 2) * (ENNReal.ofReal c₀)⁻¹ with hCstdef
  have hCst : Cst ≠ ⊤ := ENNReal.mul_ne_top (chartAreaConst_ne_top (by norm_num))
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc₀).ne')
  have htr : ∀ᶠ i in atTop, ∀ σ ∈ W, ∀ f : (X (φ i)).data.M → ℝ≥0∞,
      ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, f (χ i x) ≤ Cst * ∫⁻ y, f y
        ∂conjugateKernelMeasure (X (φ i)).data.S.base.metric (X (φ i)).kernel (s (φ i))
          (p (φ i)) (s (φ i) + σ) := by
    filter_upwards [hch.2.1 _ (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R), hell,
      hfl] with i hKU hel hfli σ hσ f
    have hK : IsCompact (χ i '' closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
      (isCompact_closedBall _ _).image_of_continuousOn ((hch.2.2 i).1.continuousOn.mono hKU)
    have hlt : s (φ i) + σ < s (φ i) := by linarith [hσ.2]
    rw [conjugateKernelMeasure_of_lt _ _ hlt]
    calc ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, f (χ i x)
        ≤ ∫⁻ x in closedBall (0 : EuclideanSpace ℝ (Fin n)) R, f (χ i x) :=
          lintegral_mono_set ball_subset_closedBall
      _ ≤ chartAreaConst E (1 / 2) * ∫⁻ y in χ i '' closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
            f y ∂riemannianVolumeMeasure 𝓘(ℝ, E) (X (φ i)).data.M
              ((X (φ i)).data.S.base.metric (s (φ i) + σ)) :=
          setLIntegral_comp_le_chartAreaConst hdim (by norm_num) _ (χ i) (hch.1 i).1
            (isCompact_closedBall _ _) hKU ((hch.2.2 i).1.of_le (by exact_mod_cast le_top))
            ((hch.2.2 i).2.1.mono hKU)
            (fun x hx v => hel σ ⟨hσ.1, by linarith [hσ.2]⟩ x hx v) f
      _ ≤ chartAreaConst E (1 / 2) * ((ENNReal.ofReal c₀)⁻¹ * ∫⁻ y, f y
            ∂(sliceVolume (X (φ i)).data.S.base.metric (s (φ i) + σ)).withDensity
              fun y => ENNReal.ofReal
                ((X (φ i)).kernel (p (φ i)) (s (φ i)) y (s (φ i) + σ))) := by
          gcongr
          exact setLIntegral_le_inv_mul_withDensity _ hK hc₀
            (by rintro _ ⟨x, hx, rfl⟩; exact hfli σ hσ x hx) f
      _ = _ := by rw [hCstdef, mul_assoc]
  -- the Gram tolerance
  set b : ℕ → ℝ := fun i => Real.sqrt (9 * (2 * δ (φ i)) / η') * (3 : ℝ) ^ η'⁻¹ with hbdef
  have hb : Tendsto b atTop (𝓝 0) := by
    have h := ((((hδφ.const_mul 2).const_mul 9).div_const η').sqrt).mul_const
      ((3 : ℝ) ^ η'⁻¹)
    simpa using h
  -- the Hessian bound
  have hHess : ∀ᶠ i in atTop,
      ∫⁻ q in W ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) R, ENNReal.ofReal (‖iteratedFDeriv ℝ 2
        (fun x => forwardChartCoordGen B y s p φ χ i j (q.1, x)) q.2‖ ^ 2) ≤
      Cst * ENNReal.ofReal C * ENNReal.ofReal (2 * (2 * δ (φ i)) / η') +
        Cst * ENNReal.ofReal (ε i * (2 + b i)) * ENNReal.ofReal (1 / 8) := by
    filter_upwards [hsmall, htr, hjt] with i hi htri hjti
    obtain ⟨hH, hs⟩ := row_conjugate_estimatesGen (X (φ i)) (p (φ i))
      (centredCoordsGen B y s p φ i) (hδ0 _) hη' hη'1 hi (hreg _) (hks _)
      (hXt _) (hsplit _)
    set Tt := s (φ i) with hTt
    set g := (X (φ i)).data.S.base.metric with hg
    set Yc := centredCoordsGen B y s p φ i with hYc
    let Hs : ℝ → ℝ≥0∞ := fun s => ∫⁻ y, ENNReal.ofReal
      (normSq0S (g s) y 2 (hessTensorAt (g s) (Yc j s) y))
      ∂conjugateKernelMeasure g (X (φ i)).kernel Tt (p (φ i)) s
    have hpt : ∀ σ ∈ W, ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, ENNReal.ofReal
        (‖iteratedFDeriv ℝ 2 (fun x => Yc j (Tt + σ) (χ i x)) x‖ ^ 2) ≤
        Cst * ENNReal.ofReal C * Hs (Tt + σ) + Cst * ENNReal.ofReal (ε i * (2 + b i)) := by
      intro σ hσ
      have hsW : Tt + σ ∈ Icc (Tt - 1 / 8) (Tt - η') := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      obtain ⟨hprob, hsm, hhc, hgc, hgb⟩ := hs _ hsW
      have hgb' : ∫ x, ((g (Tt + σ)).inner x (gradientFun (g (Tt + σ)) (Yc j (Tt + σ)) x)
          (gradientFun (g (Tt + σ)) (Yc j (Tt + σ)) x) - 1) ^ 2
          ∂conjugateKernelMeasure g (X (φ i)).kernel Tt (p (φ i)) (Tt + σ) ≤ b i := by
        simpa only [eq_self_iff_true, ite_true] using hgb j j
      calc ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, ENNReal.ofReal
            (‖iteratedFDeriv ℝ 2 (fun x => Yc j (Tt + σ) (χ i x)) x‖ ^ 2)
          ≤ ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, ENNReal.ofReal
              (C * normSq0S (g (Tt + σ)) (χ i x) 2 (hessTensorAt (g (Tt + σ)) (Yc j (Tt + σ))
                (χ i x)) + ε i * (g (Tt + σ)).inner (χ i x)
                (gradientFun (g (Tt + σ)) (Yc j (Tt + σ)) (χ i x))
                (gradientFun (g (Tt + σ)) (Yc j (Tt + σ)) (χ i x))) :=
            setLIntegral_mono' measurableSet_ball fun x hx => ENNReal.ofReal_le_ofReal
              (hjti σ ⟨hσ.1, by linarith [hσ.2]⟩ x hx _ _ (hsm j) (hsm j)).1
        _ ≤ Cst * ∫⁻ y, ENNReal.ofReal
              (C * normSq0S (g (Tt + σ)) y 2 (hessTensorAt (g (Tt + σ)) (Yc j (Tt + σ)) y) +
                ε i * (g (Tt + σ)).inner y (gradientFun (g (Tt + σ)) (Yc j (Tt + σ)) y)
                (gradientFun (g (Tt + σ)) (Yc j (Tt + σ)) y))
              ∂conjugateKernelMeasure g (X (φ i)).kernel Tt (p (φ i)) (Tt + σ) :=
            htri σ hσ fun y => ENNReal.ofReal
              (C * normSq0S (g (Tt + σ)) y 2 (hessTensorAt (g (Tt + σ)) (Yc j (Tt + σ)) y) +
                ε i * (g (Tt + σ)).inner y (gradientFun (g (Tt + σ)) (Yc j (Tt + σ)) y)
                (gradientFun (g (Tt + σ)) (Yc j (Tt + σ)) y))
        _ ≤ Cst * (ENNReal.ofReal C * Hs (Tt + σ) + ENNReal.ofReal (ε i * (2 + b i))) :=
            mul_le_mul_right (lintegral_hess_gram_le _ (hhc j) (hgc j j) hC (hε0 i) hgb') _
        _ = _ := by ring
    have hI : Icc (Tt + -1 / 8) (Tt + -η') = Icc (Tt - 1 / 8) (Tt - η') := by
      congr 1; ring
    have hHs : ∫⁻ σ in W, Hs (Tt + σ) ≤ ENNReal.ofReal (2 * (2 * δ (φ i)) / η') := by
      rw [hWdef, setLIntegral_Icc_comp_add, hI]
      exact hH j
    calc ∫⁻ q in W ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) R, ENNReal.ofReal (‖iteratedFDeriv ℝ 2
          (fun x => forwardChartCoordGen B y s p φ χ i j (q.1, x)) q.2‖ ^ 2)
        ≤ ∫⁻ σ in W, ∫⁻ x in ball (0 : EuclideanSpace ℝ (Fin n)) R, ENNReal.ofReal
            (‖iteratedFDeriv ℝ 2 (fun x => Yc j (Tt + σ) (χ i x)) x‖ ^ 2) :=
          setLIntegral_prod_le_iter W (ball (0 : EuclideanSpace ℝ (Fin n)) R) _
      _ ≤ ∫⁻ σ in W, (Cst * ENNReal.ofReal C * Hs (Tt + σ) +
            Cst * ENNReal.ofReal (ε i * (2 + b i))) :=
          setLIntegral_mono' measurableSet_Icc hpt
      _ = Cst * ENNReal.ofReal C * (∫⁻ σ in W, Hs (Tt + σ)) +
            Cst * ENNReal.ofReal (ε i * (2 + b i)) * volume W := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _
            (ENNReal.mul_ne_top hCst ENNReal.ofReal_ne_top), setLIntegral_const]
      _ ≤ _ := add_le_add (mul_le_mul_right hHs _) (mul_le_mul_right hvolW _)
  -- the limits
  have hr1 : Tendsto (fun i => ENNReal.ofReal (2 * (2 * δ (φ i)) / η')) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (((hδφ.const_mul 2).const_mul 2).div_const η')
    simpa using h
  have hr2 : Tendsto (fun i => ENNReal.ofReal (ε i * (2 + b i))) atTop (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal (hεt.mul (tendsto_const_nhds.add hb) :
      Tendsto (fun i => ε i * (2 + b i)) atTop (𝓝 (0 * (2 + 0))))
    simpa using h
  have hU1 : Tendsto (fun i => Cst * ENNReal.ofReal C * ENNReal.ofReal (2 * (2 * δ (φ i)) / η') +
      Cst * ENNReal.ofReal (ε i * (2 + b i)) * ENNReal.ofReal (1 / 8)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun i => Cst * ENNReal.ofReal C * ENNReal.ofReal (2 * (2 * δ (φ i)) / η'))
        atTop (𝓝 (Cst * ENNReal.ofReal C * 0)) :=
      ENNReal.Tendsto.const_mul hr1 (Or.inr (ENNReal.mul_ne_top hCst ENNReal.ofReal_ne_top))
    have h2 : Tendsto (fun i => Cst * ENNReal.ofReal (ε i * (2 + b i))) atTop (𝓝 (Cst * 0)) :=
      ENNReal.Tendsto.const_mul hr2 (Or.inr hCst)
    have h3 : Tendsto (fun i => Cst * ENNReal.ofReal (ε i * (2 + b i)) * ENNReal.ofReal (1 / 8))
        atTop (𝓝 (Cst * 0 * ENNReal.ofReal (1 / 8))) :=
      ENNReal.Tendsto.mul_const h2 (Or.inr ENNReal.ofReal_ne_top)
    have h := h1.add h3
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU1
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hHess] with i hi
  exact (lintegral_mono_set hWsub).trans hi

/-! ## The past slice -/

/-- The window `(-3/32, -1/32) × B(0, N + 1)` lies in the smooth window of C1a. -/
theorem pastWindow_subset_smoothGen {n : ℕ} (N : ℕ) :
    Ioo (-3 / 32 : ℝ) (-1 / 32) ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) (N + 1) ⊆
      Ioo (-1 / 9 : ℝ) (1 / 9) ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) (N + 2) := by
  rintro ⟨s, x⟩ ⟨hs, hx⟩
  refine ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
  rw [mem_ball_zero_iff] at hx ⊢
  linarith

/-- The window `(-3/32, -1/32) × B(0, N + 1)` lies in the bound window of C1a. -/
theorem pastWindow_subset_boundGen {n : ℕ} (N : ℕ) :
    Ioo (-3 / 32 : ℝ) (-1 / 32) ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) (N + 1) ⊆
      Icc (-1 / 10 : ℝ) (1 / 10) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) (N + 1) := by
  rintro ⟨s, x⟩ ⟨hs, hx⟩
  exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ball_subset_closedBall hx⟩

/-- The window `(-3/32, -1/32) × B(0, N + 1)` lies in the child's window. -/
theorem pastWindow_subset_childGen {n : ℕ} (N : ℕ) :
    Ioo (-3 / 32 : ℝ) (-1 / 32) ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) (N + 1) ⊆
      Icc (-1 / 8 : ℝ) (-(1 / 32)) ×ˢ ball (0 : EuclideanSpace ℝ (Fin n)) (N + 1) := by
  rintro ⟨s, x⟩ ⟨hs, hx⟩
  exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hx⟩

/-- The `1/32`-neighbourhood of `{-1/16} × B̄(0, R)` lies in the window when `R ≤ N`. -/
theorem pastSlice_ball_subsetGen {n : ℕ} {R : ℝ} {N : ℕ} (hRN : R ≤ N) :
    ∀ x ∈ ({-1 / 16} : Set ℝ) ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      ball x (1 / 32) ⊆ Ioo (-3 / 32 : ℝ) (-1 / 32) ×ˢ
        ball (0 : EuclideanSpace ℝ (Fin n)) (N + 1) := by
  rintro ⟨s, x⟩ ⟨hs, hx⟩ ⟨s', x'⟩ hy
  obtain ⟨h1, h2⟩ := abs_norm_lt_of_mem_ball_prodGen hy
  have hs' : s = -1 / 16 := hs
  rw [hs'] at h1
  obtain ⟨h1a, h1b⟩ := abs_lt.1 h1
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [mem_ball_zero_iff]
  have hx' := mem_closedBall_zero_iff.1 hx
  have := norm_sub_norm_le x' x
  linarith

/-- The past chart coordinate is the slice `σ = -1/16` of the forward chart coordinate. -/
theorem pastChartCoordGen_eq_forward {n k : ℕ} {X : ℕ → ClosedUnitRicciSource.{u} E}
    (B : ℕ → Matrix (Fin k) (Fin k) ℝ) (y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ) (T : ℕ → ℝ)
    (p : ∀ i, (X i).data.M) (φ : ℕ → ℕ)
    (χ : ∀ i, EuclideanSpace ℝ (Fin n) → (X (φ i)).data.M) (i : ℕ) (j : Fin k) :
    pastChartCoordGen B y T p φ χ i j =
      fun x => forwardChartCoordGen B y T p φ χ i j (-1 / 16, x) := by
  funext x
  have e : T (φ i) - 1 / 16 = T (φ i) + -1 / 16 := by ring
  simp only [pastChartCoordGen, forwardChartCoordGen]
  rw [e]

/-- **Child A2b (Gen) over the space-time Hessian `L²` decay.** `forwardFlatChartsGen` gives
the two-sided window; the child on `[-1/8, -1/32] × B(0, N + 1)` and the third joint derivative
bound of `centredForwardJointJetBoundsGen` give uniform decay of the spatial Hessian on
`{-1/16} × B̄(0, R)` (`eventually_spatialHessian_leGen`), which is the slice Hessian. Port of
`centredPastSliceHessianL2Decay_of_splittingL2` and `centredPastSliceHessianDecay_of_children`.
-/
theorem centredPastSliceHessianDecayGen_of_hessL2 (n : ℕ)
    (hL2 : CentredSplittingChartHessianL2DecayStatementGen.{u} E n (fiberFloorGen (n - 2))) :
    CentredPastSliceHessianDecayStatementGen.{u} E n := by
  intro hdim hn _hWA A X y s p B δ D hrows φ hφ U χ hreg hflat R ε hε
  have hT : ∀ i, splittingStart (s i) (δ i) 1 ≤ s i - 100 :=
    fun i => splittingStart_le_sub_hundred (hrows.tol_pos i) (hrows.tol_le i)
  have hreg3 : ∀ i, Icc (s (φ i) - 3) (s (φ i) + 3) ⊆ (X (φ i)).domain.regular :=
    fun i t ht => hrows.regular (φ i) ⟨by linarith [hT (φ i), ht.1], by linarith [ht.2]⟩
  have hflat2 := (forwardFlatChartsGen n hdim hn (fun i => X (φ i)) (fun i => s (φ i))
    (fun i => p (φ i)) U χ hreg3 hreg hflat).1
  have hJJ := centredForwardJointJetBoundsGen n (fiberFloorGen (n - 2)) hdim A X y s p B δ D
    hrows φ hφ U χ hreg hflat2
  have hC' := hL2 hdim hn A X y s p B δ D hrows φ hφ U χ hreg hflat2
  set N : ℕ := ⌈R⌉₊ with hNdef
  have hRN : R ≤ N := Nat.le_ceil R
  suffices hj : ∀ j : Fin (n - 2), ∀ᶠ i in atTop,
      ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R,
      ‖iteratedFDeriv ℝ 2 (pastChartCoordGen B y s p φ χ i j) x‖ ≤ ε by
    filter_upwards [Filter.eventually_all.2 hj] with i hi x hx j using hi j x hx
  intro j
  obtain ⟨hsm, hbd⟩ := hJJ N j
  obtain ⟨C3, hC3⟩ := hbd 3
  have hU := eventually_spatialHessian_leGen
    (F := fun i => forwardChartCoordGen B y s p φ χ i j)
    (isOpen_Ioo.prod isOpen_ball) (pastWindow_subset_smoothGen N) (pastWindow_subset_boundGen N)
    (measurableSet_Ioo.prod measurableSet_ball) (pastWindow_subset_childGen N)
    (by norm_num) (pastSlice_ball_subsetGen hRN) hsm hC3
    (hC' (1 / 32) (N + 1) (by norm_num) j) hε
  filter_upwards [hU, hsm] with i hi hsi x hx
  have hxO : ((-1 / 16 : ℝ), x) ∈ Ioo (-1 / 9 : ℝ) (1 / 9) ×ˢ
      ball (0 : EuclideanSpace ℝ (Fin n)) (N + 2) := by
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    rw [mem_ball_zero_iff]
    have := mem_closedBall_zero_iff.mp hx
    linarith
  have hCD := hsi.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds hxO)
  rw [pastChartCoordGen_eq_forward, Calculus.iteratedFDeriv_slice_eq _ _ _ 2
    (hCD.of_le (natCast_lt_infty_smooth 2).le)]
  exact hi _ ⟨rfl, hx⟩

/-- **Child A2b (Gen), proved for every `n`: Hessian decay at the past slice.** -/
theorem centredPastSliceHessianDecayGen (n : ℕ) :
    CentredPastSliceHessianDecayStatementGen.{u} E n :=
  centredPastSliceHessianDecayGen_of_hessL2 n
    (centredSplittingChartHessianL2DecayGen n (fiberFloorGen (n - 2)))

end RicciFlow.Bamler.Structure
