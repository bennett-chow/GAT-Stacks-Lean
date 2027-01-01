/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.MeasureConvergence

/-! # Fixed signed test integrals under the same pointed metric convergence -/
set_option autoImplicit false
noncomputable section
open Filter Set MeasureTheory DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology CompactlySupported
namespace RicciFlow.Geometry.Compactness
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

omit [NeZero (Module.finrank ℝ E)] in
/-- Local convergence of nonpositive densities and the actual pointed metrics
implies convergence against one fixed compact test. The test on each source
manifold is its explicit inverse-map pushforward, extended by zero. -/
theorem tendsto_integral_nonpos_density_test
    (Phi : PointedCGHMaps X P subseq) (R : SmoothRiemannianMetric I P.M)
    (bf : BumpFamily Phi) (hSrc : SourceIsSigmaCompact Phi) (hTgt : TargetIsSigmaCompact Phi)
    (a b : ℝ) (co : FlowMetricConvergenceData Phi R bf hSrc hTgt a b)
    (t : ℝ) (ht : t ∈ Icc a b)
    (v : ∀ k, (X.term (subseq (co.φ k))).M → ℝ) (vLim : P.M → ℝ)
    (hv : ∀ k, Measurable (v k)) (hvLim : Continuous vLim)
    (hv0 : ∀ k y, v k y ≤ 0)
    (hconv : TendstoLocallyUniformly
      (fun k y => v k (Phi.map (co.φ k) y)) vLim atTop)
    (f : C_c(P.M, ℝ)) :
    Tendsto
      (fun k => ∫ y,
        ((Phi.partialDiffeomorph (co.φ k)).target.indicator
          (fun z => f ((Phi.partialDiffeomorph (co.φ k)).symm z))) y * v k y
          ∂riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
            ((X.term (subseq (co.φ k))).S.base.metric t))
      atTop (𝓝 (∫ y, f y * vLim y
        ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf t))) := by
  have hvLim0 : ∀ y, vLim y ≤ 0 := by
    intro y
    exact le_of_tendsto
      (hconv.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ y))
      (Eventually.of_forall fun k => hv0 k (Phi.map (co.φ k) y))
  have h := co.tendsto_integral_map_density_of_hasCompactSupport Phi R bf hSrc hTgt a b
    t ht (fun k y => -v k y) (fun y => -vLim y) (fun k => (hv k).neg)
    hvLim.neg hconv.neg f
  have hsource (k : ℕ) :
      (∫ y, f y ∂Measure.map (Phi.partialDiffeomorph (co.φ k)).symm
        (((riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
          ((X.term (subseq (co.φ k))).S.base.metric t)).withDensity
          (fun y => ENNReal.ofReal (-v k y))).restrict
          (Phi.partialDiffeomorph (co.φ k)).target)) =
      -(∫ y, ((Phi.partialDiffeomorph (co.φ k)).target.indicator
          (fun z => f ((Phi.partialDiffeomorph (co.φ k)).symm z))) y * v k y
          ∂riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
            ((X.term (subseq (co.φ k))).S.base.metric t)) := by
    let e := Phi.partialDiffeomorph (co.φ k)
    let μ := riemannianVolumeMeasure (I := I) (M := (X.term (subseq (co.φ k))).M)
      ((X.term (subseq (co.φ k))).S.base.metric t)
    have htarget : MeasurableSet e.target := e.open_target.measurableSet
    have hinv : AEMeasurable e.symm
        ((μ.withDensity (fun y => ENNReal.ofReal (-v k y))).restrict e.target) :=
      e.toOpenPartialHomeomorph.continuousOn_symm.aemeasurable htarget
    change (∫ y, f y ∂Measure.map e.symm
      ((μ.withDensity (fun y => ENNReal.ofReal (-v k y))).restrict e.target)) =
      -(∫ y, e.target.indicator (fun z => f (e.symm z)) y * v k y ∂μ)
    erw [integral_map hinv f.continuous.aestronglyMeasurable,
      restrict_withDensity htarget,
      integral_withDensity_eq_integral_toReal_smul (hv k).neg.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have heq : (fun y => e.target.indicator (fun z => f (e.symm z)) y * v k y) =
        e.target.indicator (fun y => f (e.symm y) * v k y) := by
      funext y
      by_cases hy : y ∈ e.target
      · simp only [indicator_of_mem hy]
      · simp only [indicator_of_notMem hy, zero_mul]
    rw [heq, integral_indicator htarget, ← integral_neg]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      simp only [Pi.neg_apply]
      rw [ENNReal.toReal_ofReal (neg_nonneg.mpr (hv0 k y)), smul_eq_mul]
      change -v k y * f (e.symm y) = -(f (e.symm y) * v k y)
      ring
  have hlimit :
      (∫ y, f y ∂(riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf t)).withDensity
        (fun y => ENNReal.ofReal (-vLim y))) =
      -(∫ y, f y * vLim y ∂riemannianVolumeMeasure (I := I) (M := P.M) (co.gInf t)) := by
    erw [integral_withDensity_eq_integral_toReal_smul hvLim.measurable.neg.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_neg]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      simp only [Pi.neg_apply]
      rw [ENNReal.toReal_ofReal (neg_nonneg.mpr (hvLim0 y)), smul_eq_mul]
      ring
  simp_rw [hsource] at h
  rw [hlimit] at h
  simpa only [neg_neg] using h.neg

end RicciFlow.Geometry.Compactness
