/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Rigidity.TransferGap
import RicciFlow.Pseudolocality.Rigidity.GapCylinder

/-! # Fixed-test gap transfer inside the original selected cylinders -/
set_option autoImplicit false
noncomputable section
open Filter Set MeasureTheory DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Curvature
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

/-- The exact original fixed-test transfer conclusion, including both time
and spatial inclusion in the selected cylinder. One test, time, positive gap,
and the already chosen pointed maps persist throughout. All actual metric,
density and volume laws are explicit; shared kernel producers remain separate. -/
theorem exists_fixed_test_and_eventual_gap_in_selected_cylinder
    (Phi : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily Phi) (hSrc : SourceIsSigmaCompact Phi) (hTgt : TargetIsSigmaCompact Phi)
    {a b : ℝ} (co : FlowMetricConvergenceData Phi R bf hSrc hTgt a b)
    {tau alpha : ℝ} (htau : 0 < tau) (halpha : 0 < alpha) (ht : -tau ∈ Icc a b)
    (hcomplete : RiemannianMetricComplete (co.gInf (-tau)))
    (hcompleteSeq : ∀ k, RiemannianMetricComplete
      ((X.term (subseq (co.φ k))).S.base.metric (-tau)))
    (g : ∀ k, ℝ → SmoothRiemannianMetric I (X.term (subseq (co.φ k))).M)
    (A : ℕ → ℝ) (hA : Tendsto A atTop atTop)
    (T Q c : ℕ → ℝ) (hQ : ∀ k, 0 < Q k) (hc : ∀ k, 0 < c k)
    (hlarge : ∀ k, alpha < Q k * T k)
    (hbranch : ((∀ k, c k = Q k) ∧ tau ≤ alpha / 2) ∨
      Tendsto (fun k => Q k / c k) atTop (𝓝 0))
    (hmetric : ∀ k, (X.term (subseq (co.φ k))).S.base.metric (-tau) =
      RicciFlow.Analysis.Heat.Evolving.Pseudolocality.rescaledMetricFamily
        (g k) (c k) (hc k) (T k) (-tau))
    (hg : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (g k) (Icc 0 (T k)))
    (hcompleteTerminal : ∀ k, RiemannianMetricComplete (g k (T k)))
    (hcurv : ∀ k, ∀ t ∈ Icc (T k - alpha / (2 * Q k)) (T k),
      ∀ y ∈ riemannianClosedBallOf (g k (T k)) (X.term (subseq (co.φ k))).basepoint
        (A k / (10 * Real.sqrt (Q k))),
      Real.sqrt (Tensor0SBundle.normSq0S (g k t) y 4 (metricRm04At (g k t) y)) ≤ 4 * Q k)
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
          (∫ y in B, v k y ∂μ) ≤ -beta ∧
          B ⊆ riemannianClosedBallOf (g k (T k)) (X.term (subseq (co.φ k))).basepoint
            (A k / (10 * Real.sqrt (Q k))) := by
  obtain ⟨χ, beta, hbeta, hχc, hχs, hχ01, hχint, hgap⟩ :=
    exists_fixed_test_and_eventual_original_gap Phi R bf hSrc hTgt co htau halpha ht
      hcomplete hcompleteSeq g T Q c hQ hc hlarge hbranch hmetric
      v vhat vLim hscale hv hvLim hv0 hconv hneg
  have hlargeA := hA.eventually_gt_atTop
    (10 * Real.exp (2 * (Module.finrank ℝ E : ℝ) ^ 2 * alpha) * Real.sqrt (alpha / 2))
  refine ⟨χ, beta, hbeta, hχc, hχs, hχ01, hχint, ?_⟩
  filter_upwards [hgap, hlargeA] with k hk hAk
  dsimp only at hk ⊢
  obtain ⟨htk, htk0, hqd, hqc, hqs, hqeq, hq01, hvi, hqi, hle⟩ := hk
  refine ⟨htk, htk0, hqd, hqc, hqs, hqeq, hq01, hvi, hqi, hle, ?_⟩
  exact gap_ball_subset_selected_terminal_ball (hg k) (hcompleteTerminal k) (hQ k)
    htk htk0.1 hAk (X.term (subseq (co.φ k))).basepoint (hcurv k)

end RicciFlow.Pseudolocality.Rigidity
