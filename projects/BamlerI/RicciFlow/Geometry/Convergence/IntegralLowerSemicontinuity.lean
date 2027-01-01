/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.MeasureConvergence
import RicciFlow.MeasureTheory.Integral.CompactConvergence

/-!
# Pointed geometric lower semicontinuity

Actual pinned metric convergence and chart changes of variables produce the compact test limits.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology CompactlySupported

universe u uE uH
namespace DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type uH} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : PointedFlowSeq.{u, uE, uH} (I := I)}
  {P : PointedRiemannianManifold.{u, uE, uH} (I := I)} {subseq : ℕ → ℕ}
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.t2 PointedFlowData.sigmaCompact
private local instance : MeasurableSpace P.M := borel P.M
private local instance : BorelSpace P.M := ⟨rfl⟩
private local instance (k : ℕ) : MeasurableSpace (X.term k).M := borel (X.term k).M
private local instance (k : ℕ) : BorelSpace (X.term k).M := ⟨rfl⟩

/-- Locally uniform density convergence and actual pointed metric convergence imply
a global extended-valued lower bound, without any bound on the tails. -/
theorem FlowMetricConvergenceData.lintegral_density_le_liminf
    (Phi : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily Phi) (hSrc : SourceIsSigmaCompact Phi) (hTgt : TargetIsSigmaCompact Phi)
    (beta psi : ℝ) (co : FlowMetricConvergenceData Phi R bf hSrc hTgt beta psi)
    (t : ℝ) (ht : t ∈ Icc beta psi)
    (density : ∀ k, (X.term (subseq (co.φ k))).M → ℝ)
    (densityLim : P.M → ℝ) (hDensity : ∀ k, Measurable (density k))
    (hDensityLim : Continuous densityLim)
    (hconv : TendstoLocallyUniformly
      (fun k y => density k (Phi.map (co.φ k) y)) densityLim atTop) :
    (∫⁻ y, ENNReal.ofReal (densityLim y)
      ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf t)) ≤
    liminf (fun k => ∫⁻ y, ENNReal.ofReal (density k y)
      ∂riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
        ((X.term (subseq (co.φ k))).S.base.metric t))
      atTop := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace P.M := ChartedSpace.locallyCompactSpace H P.M
  let μ := riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf t)
  let ν := μ.withDensity (fun y => ENNReal.ofReal (densityLim y))
  have hν : ν univ = ∫⁻ y, ENNReal.ofReal (densityLim y) ∂μ := by
    simp [ν, withDensity_apply _ MeasurableSet.univ]
  rw [← hν]
  apply measure_univ_le_liminf_of_compact_tests ν _
    (fun f k => ∫⁻ y in (Phi.partialDiffeomorph (co.φ k)).target,
      ENNReal.ofReal (f ((Phi.partialDiffeomorph (co.φ k)).symm y)) *
        ENNReal.ofReal (density k y)
        ∂riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
          ((X.term (subseq (co.φ k))).S.base.metric t))
  · intro f _
    have h := co.tendsto_lintegral_mul_density_of_hasCompactSupport
      Phi R bf hSrc hTgt beta psi t ht density densityLim hDensity hDensityLim hconv f
    change Tendsto _ atTop (𝓝 (∫⁻ x, ENNReal.ofReal (f x)
      ∂μ.withDensity (fun y => ENNReal.ofReal (densityLim y))))
    rw [lintegral_withDensity_eq_lintegral_mul μ
      hDensityLim.measurable.ennreal_ofReal
      (show Measurable (fun x => ENNReal.ofReal (f x)) from
        f.continuous.measurable.ennreal_ofReal)]
    simpa only [Pi.mul_apply, mul_comm] using h
  · intro f hf k
    refine (lintegral_mono fun y => ?_).trans (setLIntegral_le_lintegral _ _)
    exact mul_le_of_le_one_left' ((ENNReal.ofReal_le_one).mpr (hf _).2)
end DifferentialGeometry.CheegerGromovCompactness
