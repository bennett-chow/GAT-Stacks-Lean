/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Rigidity.FixedTestGap
import RicciFlow.Pseudolocality.Rigidity.GapUnscaling
import RicciFlow.Pseudolocality.Rigidity.GapTimeWindow

/-! # Transfer one fixed negative test to the original moving balls -/
set_option autoImplicit false
noncomputable section
open Filter Set MeasureTheory DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology CompactlySupported
namespace RicciFlow.Pseudolocality.Rigidity
open RicciFlow.Geometry.Compactness RicciFlow.Geometry.Integration
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedFlowSeq.{u, uE, uH} I}
  {P : PointedRiemannianManifold.{u, uE, uH} I} {subseq : ℕ → ℕ}
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact
private local instance : MeasurableSpace P.M := borel P.M
private local instance : BorelSpace P.M := ⟨rfl⟩
private local instance (k : ℕ) : MeasurableSpace (X.term k).M := borel (X.term k).M
private local instance (k : ℕ) : BorelSpace (X.term k).M := ⟨rfl⟩

/-- Fixed-test transfer and exact unscaling on either selected scaling
branch. The density-scaling law remains a separate shared producer input.
The output retains the same test and maps, gives the actual original ball
gap and integrability, and places its time in the selected backward window.
Spatial inclusion in a terminal cylinder is a separate geometric obligation. -/
theorem exists_fixed_test_and_eventual_original_gap
    (Phi : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily Phi) (hSrc : SourceIsSigmaCompact Phi) (hTgt : TargetIsSigmaCompact Phi)
    {a b : ℝ} (co : FlowMetricConvergenceData Phi R bf hSrc hTgt a b)
    {tau alpha : ℝ} (htau : 0 < tau) (halpha : 0 < alpha) (ht : -tau ∈ Icc a b)
    (hcomplete : RiemannianMetricComplete (co.gInf (-tau)))
    (hcompleteSeq : ∀ k, RiemannianMetricComplete
      ((X.term (subseq (co.φ k))).S.base.metric (-tau)))
    (g : ∀ k, ℝ → SmoothRiemannianMetric I (X.term (subseq (co.φ k))).M)
    (T Q c : ℕ → ℝ) (hQ : ∀ k, 0 < Q k) (hc : ∀ k, 0 < c k)
    (hlarge : ∀ k, alpha < Q k * T k)
    (hbranch : ((∀ k, c k = Q k) ∧ tau ≤ alpha / 2) ∨
      Tendsto (fun k => Q k / c k) atTop (𝓝 0))
    (hmetric : ∀ k, (X.term (subseq (co.φ k))).S.base.metric (-tau) =
      RicciFlow.Analysis.Heat.Evolving.Pseudolocality.rescaledMetricFamily
        (g k) (c k) (hc k) (T k) (-tau))
    (v vhat : ∀ k, (X.term (subseq (co.φ k))).M → ℝ) (vLim : P.M → ℝ)
    (hscale : ∀ k y, vhat k y = (c k) ^ (-(Module.finrank ℝ E : ℝ) / 2) * v k y)
    (hv : ∀ k, Continuous (vhat k)) (hvLim : Continuous vLim)
    (hv0 : ∀ k y, vhat k y ≤ 0)
    (hconv : TendstoLocallyUniformly
      (fun k y => vhat k (Phi.map (co.φ k) y)) vLim atTop)
    (hneg : ∃ x ∈ riemannianBallOf (co.gInf (-tau)) P.basepoint (Real.sqrt tau),
      vLim x < 0) :
    ∃ χ : C^∞⟮I, P.M; ℝ⟯, ∃ beta : ℝ, 0 < beta ∧
      HasCompactSupport (χ : P.M → ℝ) ∧
      tsupport (χ : P.M → ℝ) ⊆
        riemannianBallOf (co.gInf (-tau)) P.basepoint (Real.sqrt tau) ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∫ x, χ x * vLim x
        ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf (-tau))) = -2 * beta ∧
      ∀ᶠ k in atTop,
        let s := T k - tau / c k
        let e := Phi.partialDiffeomorph (co.φ k)
        let q := e.target.indicator (fun y => χ (e.symm y))
        let B := riemannianBallOf (g k s) (X.term (subseq (co.φ k))).basepoint
          (Real.sqrt (T k - s))
        let μ := riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
          (g k s)
        s ∈ Icc (T k - alpha / (2 * Q k)) (T k) ∧ s ∈ Ioo 0 (T k) ∧
          ContMDiff I 𝓘(ℝ, ℝ) ∞ q ∧ HasCompactSupport q ∧ tsupport q ⊆ B ∧
          (∀ x ∈ e.source, q (e x) = χ x) ∧
          (∀ y, q y ∈ Icc (0 : ℝ) 1) ∧ IntegrableOn (v k) B μ ∧
          Integrable (fun y => q y * v k y) μ ∧
          (∫ y in B, v k y ∂μ) ≤ -beta := by
  obtain ⟨χ, beta, hbeta, hχc, hχs, hχ01, hχint, hgap⟩ :=
    exists_fixed_test_and_eventual_negative_ball_integral Phi R bf hSrc hTgt co ht
      hcomplete hcompleteSeq vhat vLim hv hvLim hv0 hconv (Real.sqrt_pos.mpr htau) hneg
  have htime := eventually_gap_time_mem_selected_window T Q c halpha htau hQ hc
    hlarge hbranch
  refine ⟨χ, beta, hbeta, hχc, hχs, hχ01, hχint, ?_⟩
  filter_upwards [hgap, htime] with k hk htk
  dsimp only at hk ⊢
  obtain ⟨hqd, hqc, hqs, hqeq, hq01, _, hkgap⟩ := hk
  have hball := rescaled_gap_ball_eq_original (g k) (hc k) (T k) tau
    (X.term (subseq (co.φ k))).basepoint
  rw [← hmetric k] at hball
  have hlag : T k - (T k - tau / c k) = tau / c k := by ring
  rw [hlag]
  rw [hball] at hqs
  rw [hmetric k] at hkgap
  have hle := original_ball_integral_le_of_rescaled (g k) (hc k) (T k) tau
    (X.term (subseq (co.φ k))).basepoint (v k) (vhat k) (hscale k) hkgap
  have hvi := Integrable.of_integral_ne_zero (ne_of_lt (lt_of_le_of_lt hle (neg_neg_of_pos hbeta)))
  have hvcont : Continuous (v k) := by
    have hfac : (c k) ^ (-(Module.finrank ℝ E : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (hc k) _).ne'
    have heq : v k = fun y => ((c k) ^ (-(Module.finrank ℝ E : ℝ) / 2))⁻¹ * vhat k y := by
      funext y
      rw [hscale k y, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
    rw [heq]
    exact continuous_const.mul (hv k)
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts (g k (T k - tau / c k))
  have hqi := (hqd.continuous.mul hvcont).integrable_of_hasCompactSupport
    (μ := riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
      (g k (T k - tau / c k))) hqc.mul_right
  exact ⟨htk.1, htk.2, hqd, hqc, hqs, hqeq, hq01, hvi, hqi, hle⟩

end RicciFlow.Pseudolocality.Rigidity
