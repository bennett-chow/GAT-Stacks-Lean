/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Compactness.PointedCompactIntegral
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
  {X : PointedRiemannianSeq.{u, uE, uH} I}
  {P : PointedRiemannianManifold.{u, uE, uH} I} {subseq : ℕ → ℕ}
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle
private local instance : MeasurableSpace P.M := borel P.M
private local instance : BorelSpace P.M := ⟨rfl⟩
private local instance (k : ℕ) : MeasurableSpace (X.obj k).M := borel (X.obj k).M
private local instance (k : ℕ) : BorelSpace (X.obj k).M := ⟨rfl⟩

/-- A fixed smooth negative test and compact-image integral convergence give
an eventual negative integral on the actual original slice balls. The same test,
positive gap, original maps and sequence are retained throughout. -/
theorem exists_fixed_test_and_eventual_pointed_ball_gap
    (Phi : PointedRiemannianConvergenceMaps X P subseq) (C : MetricConvergenceData Phi)
    (hcanonical : ∀ n, C.domain n = CanonicalMetricCompactness.canonicalSourceData Phi n)
    (hcomplete : MetricComplete P)
    (hcompleteSeq : ∀ i, RiemannianMetricComplete (X.obj i).metric)
    (v : ∀ i, (X.obj i).M → ℝ) (vLim : P.M → ℝ)
    (hv : ∀ i, Continuous (v i)) (hvLim : Continuous vLim)
    (hv0 : ∀ i x, v i x ≤ 0)
    (hconv : TendstoLocallyUniformly (fun n x => v (subseq n) (Phi.map n x)) vLim atTop)
    {rho : ℝ} (hrho : 0 < rho)
    (hneg : ∃ x ∈ riemannianBallOf P.metric P.basepoint rho, vLim x < 0) :
    ∃ χ : C^∞⟮I, P.M; ℝ⟯, ∃ beta : ℝ, 0 < beta ∧
      HasCompactSupport (χ : P.M → ℝ) ∧
      tsupport (χ : P.M → ℝ) ⊆ riemannianBallOf P.metric P.basepoint rho ∧
      (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∫ x, χ x * vLim x ∂riemannianVolumeMeasure I P.M P.metric) = -2 * beta ∧
      ∀ᶠ n in atTop,
        let e := Phi.partialDiffeomorph n
        let q := e.target.indicator (fun y => χ (e.symm y))
        let B := riemannianBallOf (X.obj (subseq n)).metric (X.obj (subseq n)).basepoint rho
        let μ := riemannianVolumeMeasure I (X.obj (subseq n)).M (X.obj (subseq n)).metric
        ContMDiff I 𝓘(ℝ, ℝ) ∞ q ∧ HasCompactSupport q ∧ tsupport q ⊆ B ∧
          (∀ x ∈ e.source, q (e x) = χ x) ∧
          (∀ y, q y ∈ Icc (0 : ℝ) 1) ∧ IntegrableOn (v (subseq n)) B μ ∧
          (∫ y in B, v (subseq n) y ∂μ) ≤ -beta := by
  classical
  have hBall : IsOpen (riemannianBallOf P.metric P.basepoint rho) :=
    isOpen_lt (DifferentialGeometry.Geometry.Riemannian.continuous_riemannianEDist
      P.metric P.basepoint) continuous_const
  obtain ⟨x, hx, hvx⟩ := hneg
  obtain ⟨χ, beta, hbeta, hχc, hχs, hχ01, _, hχint⟩ :=
    exists_smooth_riemannian_test_integral_eq_neg_two_mul P.metric hvLim hBall hx hvx
  let K := tsupport (χ : P.M → ℝ)
  let μ := riemannianVolumeMeasure I P.M P.metric
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts P.metric
  have hvLim0 (y : P.M) : vLim y ≤ 0 :=
    le_of_tendsto (hconv.tendstoLocallyUniformlyOn.tendsto_at (mem_univ y))
      (Eventually.of_forall fun n => hv0 (subseq n) (Phi.map n y))
  have hi : IntegrableOn vLim K μ := hvLim.continuousOn.integrableOn_compact hχc
  have hkle : (∫ y in K, vLim y ∂μ) ≤ -2 * beta := by
    have hh := (setIntegral_nonpos_le_integral_test hχc.measurableSet hi
      (fun y _hy => hvLim0 y) χ.contMDiff.continuous.measurable hχ01
      (subset_tsupport (χ : P.M → ℝ))).2
    exact hh.trans hχint.le
  have htend := tendsto_setIntegral_image_nonpos_density Phi C hcanonical hχc
    v vLim hv hvLim hv0 hconv
  have hgap := htend.eventually (gt_mem_nhds
    (show (∫ y in K, vLim y ∂μ) < -beta by linarith))
  have href (n : ℕ) : (C.domain n).referenceMetric = (C.domain n).limitMetric := by
    rw [hcanonical n]
    rfl
  have hmaps := eventually_image_compact_subset_same_ball Phi C href hcomplete hχc hrho hχs
  refine ⟨χ, beta, hbeta, hχc, hχs, hχ01, hχint, ?_⟩
  filter_upwards [hmaps, hgap] with n hn hngap
  let e := Phi.partialDiffeomorph n
  let q := e.target.indicator (fun y => χ (e.symm y))
  let B := riemannianBallOf (X.obj (subseq n)).metric (X.obj (subseq n)).basepoint rho
  let ν := riemannianVolumeMeasure I (X.obj (subseq n)).M (X.obj (subseq n)).metric
  obtain ⟨hqd, hqc, hqs, hqeq, _⟩ :=
    RicciFlow.Geometry.Manifold.compact_smooth_test_transport e χ χ.contMDiff hχc hn.1
  have hqB : tsupport q ⊆ B := hqs.trans hn.2
  have hq01 (y : (X.obj (subseq n)).M) : q y ∈ Icc (0 : ℝ) 1 := by
    by_cases hy : y ∈ e.target
    · simpa only [q, indicator_of_mem hy] using hχ01 (e.symm y)
    · simp only [q, indicator_of_notMem hy, mem_Icc, le_refl, zero_le_one, and_self]
  let : IsFiniteMeasureOnCompacts ν :=
    riemannianVolumeMeasure_isFiniteMeasureOnCompacts (X.obj (subseq n)).metric
  have hvi : IntegrableOn (v (subseq n)) B ν :=
    ((hv (subseq n)).continuousOn.integrableOn_compact
      ((hcompleteSeq (subseq n)).closedEBall_isCompact (X.obj (subseq n)).basepoint rho)).mono_set
      (by
        intro y hy
        change riemannianEDistOf (X.obj (subseq n)).metric
          (X.obj (subseq n)).basepoint y ≤ ENNReal.ofReal rho
        exact le_of_lt hy)
  have hcompare := setIntegral_mono_set hvi.neg
    (Eventually.of_forall fun y => neg_nonneg.mpr (hv0 (subseq n) y))
    (Eventually.of_forall hn.2)
  simp only [Pi.neg_apply, integral_neg] at hcompare
  refine ⟨hqd, hqc, hqB, hqeq, hq01, hvi, ?_⟩
  linarith

end RicciFlow.Pseudolocality.Rigidity
