/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.IntrinsicInjectivityRadius
import DifferentialGeometry.Geometry.Exponential.LocalDiffeomorphism
import DifferentialGeometry.Bundle.FiberBundleHausdorff

/-! # Canonical intrinsic injectivity radius in terms of the actual exponential -/
set_option autoImplicit false
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Geometry.Exponential
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- The canonical radius is the supremum of actual exponential injectivity
radii in the metric tangent norm. This includes infinite radii and avoids any
choice of orthonormal frame in subsequent consumers. -/
theorem intrinsicInjectivityRadiusOf_eq_sSup_expMap
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g) (p : M) :
    intrinsicInjectivityRadiusOf g hcomplete p =
      sSup {r : ℝ≥0∞ | InjOn (expMap g p)
        {v : TangentSpace I p | ENNReal.ofReal (Real.sqrt (g.inner p v v)) < r}} := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  let _ : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let _ : T3Space M := inferInstance
  let _ : RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  let _ : IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let metricSpace : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let _ : PseudoEMetricSpace M := metricSpace.toPseudoEMetricSpace
  let _ : @CompleteSpace M metricSpace.toUniformSpace := hcomplete.complete
  have hEnorm : IsMetricNorm (I := I) g :=
    fun x v => tensor0SBundle_enorm_eq_riemannianBundle_enorm (I := I) g x v
  change sSup (intrinsicInjRadiusSet g hEnorm p) = _
  congr 1
  ext r
  change InjOn (intrinsicFramedExp g hEnorm p) (Metric.eball (0 : E) r) ↔ _
  have hframe (v : E) : intrinsicFramedExp g hEnorm p v = expMap g p (normalFrame g p v) := by
    exact (intrinsicFrame_apply (I := I) g hEnorm p v).trans
      (congrFun (expMap_eq_expMapIntrinsic (I := I) g hEnorm p) _).symm
  have hmem (v : E) : v ∈ Metric.eball (0 : E) r ↔
      ENNReal.ofReal (Real.sqrt (g.inner p (normalFrame g p v) (normalFrame g p v))) < r := by
    simp only [Metric.mem_eball, edist_dist, dist_zero_right, normalFrame_sqrt]
  constructor
  · intro hinj v hv w hw heq
    have hv' : (normalFrame g p).symm v ∈ Metric.eball (0 : E) r := by
      rw [hmem]
      simpa only [ContinuousLinearEquiv.apply_symm_apply, Set.mem_ofPred_eq] using hv
    have hw' : (normalFrame g p).symm w ∈ Metric.eball (0 : E) r := by
      rw [hmem]
      simpa only [ContinuousLinearEquiv.apply_symm_apply, Set.mem_ofPred_eq] using hw
    apply (normalFrame g p).symm.injective
    apply hinj hv' hw'
    simpa only [hframe, ContinuousLinearEquiv.apply_symm_apply] using heq
  · intro hinj v hv w hw heq
    apply (normalFrame g p).injective
    apply hinj ((hmem v).mp hv) ((hmem w).mp hw)
    simpa only [hframe] using heq

/-- Injectivity of the actual exponential on a metric tangent ball gives a
lower bound for the same canonical intrinsic injectivity radius. -/
theorem le_intrinsicInjectivityRadiusOf_of_expMap_injOn
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g) (p : M)
    {r : ℝ≥0∞} (hinj : InjOn (expMap g p)
      {v : TangentSpace I p | ENNReal.ofReal (Real.sqrt (g.inner p v v)) < r}) :
    r ≤ intrinsicInjectivityRadiusOf g hcomplete p := by
  rw [intrinsicInjectivityRadiusOf_eq_sSup_expMap]
  exact le_sSup hinj

/-- Every strict subradius of the canonical intrinsic radius is an actual
exponential injectivity radius. No finiteness of the canonical radius is needed. -/
theorem expMap_injOn_of_lt_intrinsicInjectivityRadiusOf
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g) (p : M)
    {r : ℝ≥0∞} (hr : r < intrinsicInjectivityRadiusOf g hcomplete p) :
    InjOn (expMap g p)
      {v : TangentSpace I p | ENNReal.ofReal (Real.sqrt (g.inner p v v)) < r} := by
  rw [intrinsicInjectivityRadiusOf_eq_sSup_expMap] at hr
  obtain ⟨s, hs, hrs⟩ := lt_sSup_iff.mp hr
  exact hs.mono (fun _ hv => hv.trans hrs)

/-- The canonical intrinsic injectivity radius is strictly positive at each
point of a complete smooth Riemannian manifold. This is a local inverse-function
argument and adds neither compactness nor a uniform injectivity hypothesis. -/
theorem intrinsicInjectivityRadiusOf_pos
    (g : SmoothRiemannianMetric I M) (hcomplete : RiemannianMetricComplete g) (p : M) :
    0 < intrinsicInjectivityRadiusOf g hcomplete p := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨Φ, hzero, hagree⟩ := exists_open_nhds_expMap_diffeoOn (I := I) g p
  have hopen : IsOpen ((normalFrame g p) ⁻¹' Φ.source) :=
    Φ.open_source.preimage (normalFrame g p).continuous
  have hmem : (0 : E) ∈ (normalFrame g p) ⁻¹' Φ.source := by
    change normalFrame g p 0 ∈ Φ.source
    rw [map_zero]
    exact hzero
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen 0 hmem
  have hinj : InjOn (expMap g p)
      {v : TangentSpace I p | ENNReal.ofReal (Real.sqrt (g.inner p v v)) < ENNReal.ofReal r} := by
    intro v hv w hw heq
    have hsource (z : TangentSpace I p)
        (hz : ENNReal.ofReal (Real.sqrt (g.inner p z z)) < ENNReal.ofReal r) :
        z ∈ Φ.source := by
      have hnorm : ‖(normalFrame g p).symm z‖ = Real.sqrt (g.inner p z z) := by
        simpa only [ContinuousLinearEquiv.apply_symm_apply] using
          (normalFrame_sqrt g p ((normalFrame g p).symm z)).symm
      have hball : (normalFrame g p).symm z ∈ Metric.ball (0 : E) r := by
        rw [Metric.mem_ball, dist_zero_right, hnorm]
        exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (Real.sqrt_nonneg _)).mp hz
      have h := hsub hball
      change normalFrame g p ((normalFrame g p).symm z) ∈ Φ.source at h
      simpa only [ContinuousLinearEquiv.apply_symm_apply] using h
    exact Φ.toPartialEquiv.injOn (hsource v hv) (hsource w hw)
      ((hagree v (hsource v hv)).trans (heq.trans (hagree w (hsource w hw)).symm))
  exact (ENNReal.ofReal_pos.mpr hr).trans_le
    (le_intrinsicInjectivityRadiusOf_of_expMap_injOn g hcomplete p hinj)

end RicciFlow.Geometry.Exponential
