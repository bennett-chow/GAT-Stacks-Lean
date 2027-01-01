/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameEnvelopeCorrector
import RicciFlow.Geometry.Hodge.FrameTensorComplementNorm
import RicciFlow.Geometry.Connection.StationaryGaugeIteration
import RicciFlow.Geometry.Connection.GeometricLieCoframeLimit
import RicciFlow.Geometry.Connection.MetricCoframeLimitBounds
import RicciFlow.Geometry.Connection.TorsionMeanLimitBound
import RicciFlow.Geometry.Connection.GaugeIterationSymmetry
import RicciFlow.Geometry.Connection.GaugeLimitSymmetry

/-! # A small actual parallelism produces a quantitative equivariant Lie coframe

Initial scalar variance and normalized Sobolev estimates and sufficiently small
full torsion construct the actual stationary gauge iteration and its limiting
Lie bracket and weak coframe. No corrector producer, future sequence, convergence,
or symmetry of a future iterate is an input. Every initial isometry with constant
frame action acts on the same limiting bracket and coframe.
-/

noncomputable section
open Bundle Filter Manifold MeasureTheory ContinuousLinearMap
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry
open Geometry.Hodge.Frame Integral.Measure Geometry.Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [NeZero (Module.finrank ℝ E)]
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Small full torsion and initial scalar analytic estimates construct a
nondegenerate weak Lie coframe, with explicit metric and bracket bounds and
every original constant orthogonal frame symmetry. -/
theorem exists_equivariant_lie_coframe_of_small_parallelism
    (P₀ : SmoothOrthonormalParallelism I M ι) (b : M)
    {C₀ S₀ κ t₀ η : ℝ} (hC₀ : 0 ≤ C₀) (hS₀ : 0 ≤ S₀) (hκ : 1 < κ)
    (ht₀ : 0 ≤ t₀) (htmax : 2 * t₀ ≤ 1) (hη : η ≤ 1 / 2)
    (hgap : ∀ f : C^∞⟮I, M; ℝ⟯,
      let ν := riemannianVolumeMeasure I M P₀.metric
      (∫ x, ‖f x - ⨍ y, f y ∂ν‖ ^ 2 ∂ν) ≤
        C₀ * ∫ x, normGradSqFun P₀.metric f x ∂ν)
    (hsob : ∀ f : C^∞⟮I, M; ℝ⟯,
      let ν := riemannianVolumeMeasure I M P₀.metric
      let ν₁ := (ν Set.univ)⁻¹ • ν
      (∫ x, ‖f x‖ ^ (2 * κ) ∂ν₁) ^ κ⁻¹ ≤
        S₀ * ((∫ x, ‖f x‖ ^ 2 ∂ν₁) + ∫ x, normGradSqFun P₀.metric f x ∂ν₁))
    (hT₀ : ∀ x, orderedTorsionNorm P₀.metric P₀.connection P₀.frame x ≤ t₀) :
    let Q := Real.exp (4 * η)
    let C := C₀ * Q ^ (Module.finrank ℝ E + 1)
    let c := Q ^ Module.finrank ℝ E
    let S := S₀ * c ^ κ⁻¹ * c * (1 + Q)
    let Kσ := coframeCorrectionSupConstant (Fintype.card ι) C S κ
    let Kρ := coframeResidualSupConstant (Fintype.card ι) C S κ
    9 * (3 * (Fintype.card ι : ℝ) ^ 4 + (Fintype.card ι : ℝ) ^ 6) *
      (2 * t₀) ^ 2 * C ≤ 1 / 2 →
    36 * (5 * (Fintype.card ι : ℝ) ^ 5 + (Fintype.card ι : ℝ) ^ 6) *
      (2 * t₀) ^ 2 * (8 * (C + 1)) ≤ 1 / 2 →
    4 * (48 * (Kσ + Kρ)) * t₀ ≤ Real.log 2 →
    4 * (48 * (Kσ + Kρ)) * t₀ ≤ η →
    ∃ B : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι,
      (∀ u v, B u v = -B v u) ∧
      (∀ u v w, B (B u v) w + B (B v w) u + B (B w u) v = 0) ∧
      ‖B‖ ≤ 2 * t₀ ∧
    ∃ omegaL : ∀ x : M, TangentSpace I x ≃L[ℝ] EuclideanSpace ℝ ι,
      (∀ p : M,
        let omega := oneFormInExtChart (fun x => (omegaL x).toContinuousLinearMap) p
        ContinuousOn omega (extChartAt I p).target ∧
        ∀ u v, ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
          tsupport f ⊆ (extChartAt I p).target →
          (∫ y, (fderiv ℝ f y u) • omega y v - (fderiv ℝ f y v) • omega y u ∂μ) =
            ∫ y, f y • B (omega y u) (omega y v) ∂μ) ∧
      (∀ x v, P₀.metric.inner x v v ≤ Q * ‖omegaL x v‖ ^ 2 ∧
        ‖omegaL x v‖ ^ 2 ≤ Q * P₀.metric.inner x v v) ∧
      ∀ (Φ : M ≃ₘ⟮I, I⟯ M) (A : ι → ι → ℝ),
        (∀ x v w, P₀.metric.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) =
          P₀.metric.inner x v w) →
        (∀ i x, mfderiv I I Φ x (P₀.frame i x) = ∑ j, A i j • P₀.frame j (Φ x)) →
        ∃ L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι,
          L.toContinuousLinearEquiv.toContinuousLinearMap =
            (Matrix.toEuclideanLin (Matrix.transpose A)).toContinuousLinearMap ∧
          (∀ u v, L (B u v) = B (L u) (L v)) ∧
          ∀ x, (omegaL (Φ x)).toContinuousLinearMap.comp (mfderiv I I Φ x) =
            L.toContinuousLinearEquiv.toContinuousLinearMap.comp
              (omegaL x).toContinuousLinearMap := by
  intro Q C c S Kσ Kρ hsmall hprojection hrec hbudget
  have hKσ : 0 ≤ Kσ := coframeCorrectionSupConstant_nonneg _ _ _ _
  have hKρ : 0 ≤ Kρ := coframeResidualSupConstant_nonneg _ _ _ _
  have hQ : 0 < Q := Real.exp_pos _
  have htmax0 : 0 ≤ 2 * t₀ := mul_nonneg (by norm_num) ht₀
  have hQ₀ := orderedBilinearNorm_torsionMeanComplement_le P₀.metric P₀.connection
    P₀.frame P₀.isFrame P₀.orthonormal P₀.parallel hT₀
  obtain ⟨t, u, P, φ, hφ, _, _, hPzero, hsu, hsδ, hδsum, hstu, hstage⟩ :=
    exists_gauge_sequence_of_stationary_correctors P₀ hKσ hKρ ht₀ htmax0 le_rfl
      hrec hbudget hT₀ hQ₀ (by
        intro P t u hcmp ht htt hu _ hT hQbound
        have hB (x : M) := sum_torsionFluctuation_sq_le_of_tensor_bound
          P.metric P.frame P.isFrame P.orthonormal P.connection P.parallel x (hQbound x)
        obtain ⟨α, hα, _⟩ := existsUnique_coframeCorrection_of_metric_envelope
          P₀.metric P.metric hQ hC₀ hS₀ hκ hgap hsob hcmp
          P.frame P.isFrame P.orthonormal P.connection P.parallel ht hu htt htmax
          hT hsmall hprojection (fun x => (hB x).trans (by nlinarith [sq_nonneg u]))
        exact ⟨α, hα⟩)
  let δ := fun n => (48 * (Kσ + Kρ)) * u n
  have hδ0 (n : ℕ) : 0 ≤ δ n := mul_nonneg (by positivity) (hstage n).2.2.1
  have hδ (n : ℕ) : δ n ≤ 1 / 2 := by
    have hle : δ n ≤ ∑' k, δ k := hsδ.le_tsum n (fun k _ => hδ0 k)
    exact hle.trans (hδsum.trans hη)
  have hnext (n : ℕ) := (hstage n).2.2.2.2.1
  have hsize (n : ℕ) := (hstage n).2.2.2.2.2.1
  have hT (n : ℕ) := (hstage n).2.2.2.2.2.2.1
  have hfluct (n : ℕ) := (hstage n).2.2.2.2.2.2.2.1
  have hcmp (n : ℕ) := (hstage n).2.2.2.2.2.2.2.2.1
  have hcorrect (n : ℕ) := (hstage n).2.2.2.2.2.2.2.2.2.1
  have hres (n : ℕ) := (hstage n).2.2.2.2.2.2.2.2.2.2
  have hTunif (n : ℕ) (x : M) :
      orderedTorsionNorm (P n).metric (P n).connection (P n).frame x ≤ 2 * t₀ :=
    (hT n x).trans (hstage n).2.1
  have hε : Tendsto u atTop (𝓝 0) := hsu.tendsto_atTop_zero
  have hg (n : ℕ) : (P (n + 1)).metric = (P n).metric.gaugeMetric (φ n) (hφ n) := by
    rw [hnext n, SmoothOrthonormalParallelism.gauge_metric]
  have hX (n : ℕ) (i : ι) (x : M) :
      (P (n + 1)).frame i x = (φ n x).symm ((P n).frame i x) := by
    rw [hnext n, SmoothOrthonormalParallelism.gauge_frame]
  have hresSum : Summable (fun n => 24 * (Kσ + Kρ) * t n * u n) := by
    simpa only [mul_assoc] using hstu.mul_left (24 * (Kσ + Kρ))
  obtain ⟨B, hB, _, hskew, hjac, omegaL, _, _, hcharts, _⟩ :=
    exists_lie_coframe_limit_of_summable_residual (fun n => (P n).metric)
      (fun n => (P n).connection) (fun n => (P n).frame)
      (fun n => (P n).isFrame) (fun n => (P n).orthonormal) (fun n => (P n).parallel)
      φ hφ hg hX δ hδ0 hδ hsize hsδ (fun n => 24 * (Kσ + Kρ) * t n * u n)
      hresSum hres b u hε hfluct (μ := μ)
  have hnorm := norm_torsion_mean_limit_le (fun n => (P n).metric)
    (fun n => (P n).connection) (fun n => (P n).frame)
    (fun n => (P n).isFrame) (fun n => (P n).orthonormal) (fun n => (P n).parallel)
    b B hB hTunif
  have hmetric := metric_comparison_of_chartwise_coframe_limit P₀.metric
    (fun n => (P n).metric) (fun n => (P n).frame)
    (fun n => (P n).isFrame) (fun n => (P n).orthonormal)
    (fun x => (omegaL x).toContinuousLinearMap) (fun p => (hcharts p).2.1)
    (fun n x v => (hcmp n x v).1) (fun n x v => (hcmp n x v).2)
  refine ⟨B, hskew, hjac, hnorm, omegaL,
    (fun p => ⟨(hcharts p).1, (hcharts p).2.2⟩), hmetric, ?_⟩
  intro Φ A hmetric₀ hAX₀
  have hsym := gauge_sequence_symmetry_of_stationary_correctors P φ hφ hnext
    hQ hC₀ htmax0 (by simpa only [hPzero] using hcmp)
    (by simpa only [hPzero] using hgap) hTunif hsmall hprojection hcorrect Φ A
    (by simpa only [hPzero] using hmetric₀) (by simpa only [hPzero] using hAX₀)
  exact exists_isometry_action_on_lie_coframe_limit (fun n => (P n).metric)
    (fun n => (P n).frame) (fun n => (P n).isFrame) (fun n => (P n).orthonormal)
    b B hB (fun x => (omegaL x).toContinuousLinearMap)
    (fun p => (hcharts p).2.1) Φ A (fun n => (hsym n).1) (fun n => (hsym n).2.1)

end DifferentialGeometry
