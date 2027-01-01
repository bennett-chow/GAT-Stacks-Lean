/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Compactness.PointedDensityIntegral
import RicciFlow.Geometry.Compactness.FlowBallCapture
import RicciFlow.Geometry.Integration.NegativeTest
import RicciFlow.Geometry.Manifold.CompactTestTransport
import RicciFlow.MeasureTheory.Integral.NegativeTest

/-! # Fixed signed test integrals under the same pointed metric convergence -/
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

/-- A single negative limit value produces one fixed smooth test and one
positive integral gap, transported by the original pointed maps to the actual
original slice balls. All integrability needed for the ball comparison is
derived from slice completeness and continuity. -/
theorem exists_fixed_test_and_eventual_negative_ball_integral
    (Phi : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily Phi) (hSrc : SourceIsSigmaCompact Phi) (hTgt : TargetIsSigmaCompact Phi)
    {a b : ℝ} (co : FlowMetricConvergenceData Phi R bf hSrc hTgt a b)
    {t : ℝ} (ht : t ∈ Icc a b)
    (hcomplete : RiemannianMetricComplete (co.gInf t))
    (hcompleteSeq : ∀ k, RiemannianMetricComplete
      ((X.term (subseq (co.φ k))).S.base.metric t))
    (v : ∀ k, (X.term (subseq (co.φ k))).M → ℝ) (vLim : P.M → ℝ)
    (hv : ∀ k, Continuous (v k)) (hvLim : Continuous vLim)
    (hv0 : ∀ k y, v k y ≤ 0)
    (hconv : TendstoLocallyUniformly
      (fun k y => v k (Phi.map (co.φ k) y)) vLim atTop)
    {rho : ℝ} (hrho : 0 < rho)
    (hneg : ∃ x ∈ riemannianBallOf (co.gInf t) P.basepoint rho, vLim x < 0) :
    ∃ χ : C^∞⟮I, P.M; ℝ⟯, ∃ beta : ℝ, 0 < beta ∧
      HasCompactSupport (χ : P.M → ℝ) ∧
      tsupport (χ : P.M → ℝ) ⊆ riemannianBallOf (co.gInf t) P.basepoint rho ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∫ x, χ x * vLim x
        ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf t)) = -2 * beta ∧
      ∀ᶠ k in atTop,
        let e := Phi.partialDiffeomorph (co.φ k)
        let q := e.target.indicator (fun y => χ (e.symm y))
        let B := riemannianBallOf ((X.term (subseq (co.φ k))).S.base.metric t)
          (X.term (subseq (co.φ k))).basepoint rho
        ContMDiff I 𝓘(ℝ, ℝ) ∞ q ∧ HasCompactSupport q ∧ tsupport q ⊆ B ∧
          (∀ x ∈ e.source, q (e x) = χ x) ∧
          (∀ y, q y ∈ Icc (0 : ℝ) 1) ∧
          Integrable (fun y => q y * v k y)
            (riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
              ((X.term (subseq (co.φ k))).S.base.metric t)) ∧
          (∫ y in B, v k y
            ∂riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
              ((X.term (subseq (co.φ k))).S.base.metric t)) ≤ -beta := by
  classical
  have hBall : IsOpen (riemannianBallOf (co.gInf t) P.basepoint rho) :=
    isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist
      (co.gInf t) P.basepoint) continuous_const
  obtain ⟨x, hx, hvx⟩ := hneg
  obtain ⟨χ, beta, hbeta, hχc, hχs, hχ01, _, hχint⟩ :=
    exists_smooth_riemannian_test_integral_eq_neg_two_mul (co.gInf t) hvLim hBall hx hvx
  let f : C_c(P.M, ℝ) := ⟨⟨χ, χ.contMDiff.continuous⟩, hχc⟩
  have htend := tendsto_integral_nonpos_density_test Phi R bf hSrc hTgt a b co t ht
    v vLim (fun k => (hv k).measurable) hvLim hv0 hconv f
  change Tendsto _ atTop (𝓝 (∫ x, χ x * vLim x
    ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf t))) at htend
  rw [hχint] at htend
  have hgap := htend.eventually (gt_mem_nhds (by linarith : -2 * beta < -beta))
  have hmaps := eventually_image_compact_subset_same_ball_of_flow
    Phi R bf hSrc hTgt co ht hcomplete hχc hrho hχs
  refine ⟨χ, beta, hbeta, hχc, hχs, hχ01, hχint, ?_⟩
  filter_upwards [hmaps, hgap] with k hk hkgap
  let e := Phi.partialDiffeomorph (co.φ k)
  let q := e.target.indicator (fun y => χ (e.symm y))
  let B := riemannianBallOf ((X.term (subseq (co.φ k))).S.base.metric t)
    (X.term (subseq (co.φ k))).basepoint rho
  let μ := riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
    ((X.term (subseq (co.φ k))).S.base.metric t)
  obtain ⟨hqd, hqc, hqs, hqeq, _⟩ :=
    RicciFlow.Geometry.Manifold.compact_smooth_test_transport e χ χ.contMDiff hχc hk.1
  have hqB : tsupport q ⊆ B := hqs.trans hk.2
  have hq01 : ∀ y, q y ∈ Icc (0 : ℝ) 1 := by
    intro y
    by_cases hy : y ∈ e.target
    · simpa only [q, indicator_of_mem hy] using hχ01 (e.symm y)
    · simp only [q, indicator_of_notMem hy, mem_Icc, le_refl, zero_le_one, and_self]
  have hBm : MeasurableSet B :=
    (isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist
      ((X.term (subseq (co.φ k))).S.base.metric t)
      (X.term (subseq (co.φ k))).basepoint) continuous_const).measurableSet
  let := riemannianVolumeMeasure_isFiniteMeasureOnCompacts
    ((X.term (subseq (co.φ k))).S.base.metric t)
  have hvi : IntegrableOn (v k) B μ :=
    ((hv k).continuousOn.integrableOn_compact
      ((hcompleteSeq k).closedEBall_isCompact
        (X.term (subseq (co.φ k))).basepoint rho)).mono_set (by
        intro y hy
        change riemannianEDistOf ((X.term (subseq (co.φ k))).S.base.metric t)
          (X.term (subseq (co.φ k))).basepoint y ≤ ENNReal.ofReal rho
        exact le_of_lt hy)
  obtain ⟨hi, hle⟩ := setIntegral_nonpos_le_integral_test hBm hvi
    (fun y _ => hv0 k y) hqd.continuous.measurable hq01
    (fun y hy => hqB (subset_closure hy))
  exact ⟨hqd, hqc, hqB, hqeq, hq01, hi, hle.trans (le_of_lt hkgap)⟩

end RicciFlow.Pseudolocality.Rigidity
