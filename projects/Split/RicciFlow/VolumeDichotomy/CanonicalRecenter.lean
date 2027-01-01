/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.Canonical

/-! # The exact canonical recentering used by the closed diagonal

The fixed spatial diffeomorphism and factor one half identify the flow with
its re-timing from old time minus one. This is an identity of actual metric
families and does not invoke Ricci-flow uniqueness or bounded curvature.
-/
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Analysis.ODE DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

omit [CompleteSpace E] in
/-- The actual complete potential flow obeys the autonomous group law. -/
theorem canonicalFlowMap_add
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (σ : ℝ)
    (hc : RiemannianMetricComplete g) (hs : gradientRicciSoliton g f σ)
    (x : M) (s t : ℝ) :
    canonicalFlowMap g f σ hc hs (s + t) x =
      canonicalFlowMap g f σ hc hs t (canonicalFlowMap g f σ hc hs s x) := by
  unfold canonicalFlowMap
  exact curveAt_add _ ((gradFun_contMDiff_total_section g f.contMDiff).of_le (by decide))
    _ x s t

/-- The logarithmic soliton time parameters split exactly under old time
minus one followed by dilation by two. -/
theorem canonicalFlowParameter_recenter {t : ℝ} (ht : t < 1) :
    -canonicalFlowParameter 1 (-1) + canonicalFlowParameter 1 (-1 + 2 * t) =
      canonicalFlowParameter 1 t := by
  simp only [canonicalFlowParameter, one_ne_zero, ↓reduceIte, one_mul, div_one]
  rw [show 1 - (-1 + 2 * t) = 2 * (1 - t) by ring,
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by linarith : 1 - t ≠ 0)]
  norm_num

omit [CompleteSpace E] in
/-- A fixed time-independent spatial gauge identifies the re-timed canonical
flow with the original canonical flow at every time before its singular time. -/
theorem canonicalMetricFamily_recenter_minus_one
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hc : RiemannianMetricComplete g) (hs : gradientRicciSoliton g f 1)
    {t : ℝ} (ht : t < 1) :
    scaleMetric (1 / 2 : ℝ) (by norm_num)
      (Diffeomorph.pullbackMetric (canonicalMetricFamily g f 1 hc hs (-1 + 2 * t))
        (canonicalFlowDiffeomorph g f 1 hc hs (canonicalFlowParameter 1 (-1))).symm) =
      canonicalMetricFamily g f 1 hc hs t := by
  have ht' : t ∈ canonicalTimeDomain 1 := mem_canonicalTimeDomain_iff.mpr (by linarith)
  have hτ : -1 + 2 * t ∈ canonicalTimeDomain 1 :=
    mem_canonicalTimeDomain_iff.mpr (by linarith)
  have hcomp :
      (canonicalFlowDiffeomorph g f 1 hc hs (canonicalFlowParameter 1 (-1))).symm.trans
        (canonicalFlowDiffeomorph g f 1 hc hs (canonicalFlowParameter 1 (-1 + 2 * t))) =
      canonicalFlowDiffeomorph g f 1 hc hs (canonicalFlowParameter 1 t) := by
    ext x
    change canonicalFlowDiffeomorph g f 1 hc hs (canonicalFlowParameter 1 (-1 + 2 * t))
      ((canonicalFlowDiffeomorph g f 1 hc hs (canonicalFlowParameter 1 (-1))).symm x) = _
    simp only [canonicalFlowDiffeomorph_apply, canonicalFlowDiffeomorph_symm_apply,
      ← canonicalFlowMap_add, canonicalFlowParameter_recenter ht]
  rw [canonicalMetricFamily_eq g f 1 hc hs hτ, canonicalMetricFamily_eq g f 1 hc hs ht']
  unfold canonicalMetric
  rw [Diffeomorph.pullbackMetric_trans, hcomp]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  simp only [scaleMetric_inner, Diffeomorph.pullbackMetric_inner]
  ring

end RicciFlow.VolumeDichotomy
