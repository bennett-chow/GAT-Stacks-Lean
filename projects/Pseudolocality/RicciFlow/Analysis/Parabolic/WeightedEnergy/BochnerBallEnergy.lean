/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.WeightedEnergy.BochnerInnerEnergy
import RicciFlow.Analysis.Parabolic.WeightedEnergy.SignedBallGradientEnergy

/-! # Actual Hessian energy on concentric reference balls -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open RicciFlow.Geometry.Flow
open DifferentialGeometry.Analysis.Parabolic.Energy
open DifferentialGeometry.Analysis.Laplacian
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Parabolic
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual distance and time cutoffs control the Hessian energy on the inner
reference ball and later interval. No derivative cutoff is supplied by the caller. -/
theorem bochner_ball_hessian_energy_le
    (q : SmoothRiemannianMetric I M) (g : ℝ → SmoothRiemannianMetric I M)
    {a b c d τ C L S : ℝ} (hflow : IsRicciFlowOn g (Icc a b))
    (hac : a < c) (hcτ : c < τ) (hτd : τ ≤ d) (hdb : d < b)
    (hC : 0 < C) (hL : 0 < L) (hS : 0 ≤ S)
    (o : M) {r ρ R : ℝ} (hr : 0 ≤ r) (hrρ : r < ρ) (hρR : ρ < R)
    (hK : IsCompact (riemannianClosedBallOf q o R))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry u) (Ioo a b ×ˢ univ))
    (heq : ∀ t ∈ Ioo a b, ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g t)) (g t) (u t) x) t)
    (hlower : ∀ t ∈ Icc c d, ∀ x ∈ riemannianClosedBallOf q o R, ∀ v : TangentSpace I x,
      q.inner x v v ≤ C * (g t).inner x v v)
    (hupper : ∀ t ∈ Icc c d, ∀ x ∈ riemannianClosedBallOf q o R, ∀ v : TangentSpace I x,
      (g t).inner x v v ≤ L * q.inner x v v)
    (hscalar : ∀ t ∈ Ioo c d, ∀ x ∈ riemannianClosedBallOf q o R,
      -S ≤ DifferentialGeometry.Geometry.Curvature.metricScalarAt (g t) x) :
    (∫ t in τ..d, ∫ x in riemannianClosedBallOf q o r,
      chartHessFrobeniusSq (g t) (u t) x ∂riemannianVolumeMeasure I M (g t)) ≤
      (4 * (C * (R - ρ)⁻¹ ^ 2) + S + 2 * (timeCutoffDerivConstant / (τ - c))) *
        (∫ t in c..d, ∫ x in riemannianClosedBallOf q o R,
          normGradSqFun (g t) (u t) x ∂riemannianVolumeMeasure I M (g t)) := by
  have hρ : 0 < ρ := hr.trans_lt hrρ
  obtain ⟨w, hw01, hwone, hwK, _, hw, _, hwgrad⟩ :=
    RicciFlow.Geometry.Metric.exists_compact_ball_distance_cutoff q o hρ.le hρR hK
  have hB : 0 ≤ C * (R - ρ)⁻¹ ^ 2 := mul_nonneg hC.le (sq_nonneg _)
  have hD : 0 ≤ timeCutoffDerivConstant / (τ - c) :=
    div_nonneg timeCutoffDerivConstant_nonneg (sub_nonneg.mpr hcτ.le)
  have hgrad (t : ℝ) (ht : t ∈ Icc c d) (x : M) (hx : x ∈ tsupport w) :
      (g t).inner x (gradientFun (g t) w x) (gradientFun (g t) w x) ≤ C * (R - ρ)⁻¹ ^ 2 :=
    (inner_gradFun_le_of_metric_lower_bound q (g t) w x C (hlower t ht x (hwK hx))).trans
      (mul_le_mul_of_nonneg_left (hwgrad x) hC.le)
  have hVK : riemannianClosedBallOf q o r ⊆ riemannianClosedBallOf q o R :=
    fun _ hx => hx.trans (ENNReal.ofReal_le_ofReal (hrρ.trans hρR).le)
  have hV := hK.of_isClosed_subset
    (DifferentialGeometry.Geometry.Metric.isClosed_riemannianClosedBallOf q o r) hVK
  apply compact_bochner_inner_energy_le q g hflow (hcτ.le.trans hτd) hac hdb
    u hu heq w hw (fun x => (hw01 x).1) (fun x => (hw01 x).2) hK hwK hL hS hB hD hgrad
    (fun t ht x hx => hlower t ht x (hwK hx))
    (fun t ht x hx => hupper t ht x (hwK hx))
    (fun t ht x hx => hscalar t ht x (hwK hx))
    (timeCutoff c τ) (timeCutoffDeriv c τ)
    (contDiff_timeCutoff c τ).continuous.continuousOn
    (contDiff_timeCutoffDeriv c τ).continuous.continuousOn
    (fun t _ => hasDerivAt_timeCutoff c τ t) (timeCutoff_eq_zero c hcτ)
    (fun t _ => timeCutoff_mem_Icc c τ t) (fun t _ => timeCutoffDeriv_le hcτ t)
    ⟨hcτ.le, hτd⟩ hV ?_ (fun _ ht => timeCutoff_eq_one_of_le hcτ ht.1)
  intro x hx
  apply hwone x
  have hd' : (riemannianEDistOf q o x).toReal ≤ (ENNReal.ofReal r).toReal :=
    ENNReal.toReal_mono (by simp) hx
  rw [ENNReal.toReal_ofReal hr] at hd'
  exact hd'.trans hrρ.le

end RicciFlow.Analysis.Parabolic
