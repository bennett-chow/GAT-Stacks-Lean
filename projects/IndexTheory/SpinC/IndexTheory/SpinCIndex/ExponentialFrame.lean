import DifferentialGeometry.Geometry.Exponential.Inverse.Branch
import DifferentialGeometry.Geometry.Exponential.Intrinsic.Geodesic.Smoothness
import IndexTheory.SpinCIndex.CoordinateVectorField
import IndexTheory.SpinCIndex.ChartRestriction

/-!
# Intrinsic exponential charts in the prescribed frame

Compose the original smooth exponential inverse branch with the SUPPLIED
continuous linear tangent frame. Prove its center value and differential,
its actual geodesic axes, the coordinate fields' center values and metric
pairings, and the diagonal Levi-Civita correction. A positive-ball restriction
preserves all these data. No arbitrary normal frame replaces the prescribed
one. Orthonormality and orientation are retained from that supplied frame;
they are not asserted for an arbitrary linear frame or away from the center.

The existence theorem uses the original intrinsic metric and completeness
preconditions. Compact-metric consumers discharge them from the same metric.
This fixes one center: smooth dependence on a moving center and uniform radii
are separate obligations, as is assembly with the graded spinor coframe.
-/

noncomputable section
open Bundle DifferentialGeometry Filter Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology

namespace IndexTheory.SpinCIndex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]

-- Scoped to this section: retain the intrinsic metric instances expected by
-- the pinned exponential API; importing this module changes no instance attribute.
section IntrinsicMetricNorm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]

/-- The original intrinsic exponential branch expressed in the prescribed frame. -/
def exponentialChartInFrame {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {p : M} (B : ExponentialInverseBranch g hEnorm p)
    (f : E ≃L[ℝ] TangentSpace I p) : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞ :=
  ((f.trans (tangentSpaceModelContinuousLinearEquiv (I := I) p)).toDiffeomorph.toPartialDiffeomorph).trans B.hom

/-- The exact source is the preimage under the prescribed linear frame change. -/
theorem exponentialChartInFrame_source {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {p : M} (B : ExponentialInverseBranch g hEnorm p)
    (f : E ≃L[ℝ] TangentSpace I p) :
    (exponentialChartInFrame B f).source =
      (fun v => tangentSpaceModelContinuousLinearEquiv (I := I) p (f v)) ⁻¹' B.hom.source := by
  change univ ∩ _ = _
  rw [univ_inter]
  rfl

/-- Changing the source frame retains the exact original branch target. -/
theorem exponentialChartInFrame_target {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {p : M} (B : ExponentialInverseBranch g hEnorm p)
    (f : E ≃L[ℝ] TangentSpace I p) :
    (exponentialChartInFrame B f).target = B.dom := by
  change B.hom.target ∩ B.hom.symm ⁻¹' (univ : Set E) = B.hom.target
  simp only [preimage_univ, inter_univ]

/-- The chart is the original branch after the prescribed frame change. -/
theorem exponentialChartInFrame_apply {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {p : M} (B : ExponentialInverseBranch g hEnorm p)
    (f : E ≃L[ℝ] TangentSpace I p) (v : E) :
    exponentialChartInFrame B f v = B.hom (tangentSpaceModelContinuousLinearEquiv (I := I) p (f v)) := rfl

/-- On the actual source the chart equals the original intrinsic exponential. -/
theorem exponentialChartInFrame_eq_exp {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {p : M} (B : ExponentialInverseBranch g hEnorm p)
    (f : E ≃L[ℝ] TangentSpace I p) {v : E}
    (hv : v ∈ (exponentialChartInFrame B f).source) :
    exponentialChartInFrame B f v = expMapIntrinsic g hEnorm p (f v) := by
  rw [exponentialChartInFrame_source] at hv
  rw [exponentialChartInFrame_apply]
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using (B.hom_eq hv).symm

/-- Zero belongs to the new source when it belongs to the original branch source. -/
theorem exponentialChartInFrame_zero_mem {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {p : M} (B : ExponentialInverseBranch g hEnorm p)
    (f : E ≃L[ℝ] TangentSpace I p) (h₀ : (0 : E) ∈ B.hom.source) :
    (0 : E) ∈ (exponentialChartInFrame B f).source := by
  rw [exponentialChartInFrame_source]
  simpa only [mem_preimage, map_zero] using h₀

/-- The actual chart center is the supplied original point. -/
theorem exponentialChartInFrame_zero {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {p : M} (B : ExponentialInverseBranch g hEnorm p)
    (f : E ≃L[ℝ] TangentSpace I p) (h₀ : (0 : E) ∈ B.hom.source) :
    exponentialChartInFrame B f 0 = p := by
  rw [exponentialChartInFrame_eq_exp B f (exponentialChartInFrame_zero_mem B f h₀), map_zero,
    expMapIntrinsic_zero]

/-- Each axis agrees with the original intrinsic geodesic wherever it is defined. -/
theorem exponentialChartInFrame_axis {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {p : M} (B : ExponentialInverseBranch g hEnorm p)
    (f : E ≃L[ℝ] TangentSpace I p) (v : E) {t : ℝ}
    (ht : t • v ∈ (exponentialChartInFrame B f).source) :
    exponentialChartInFrame B f (t • v) = intrinsicGeodesic g hEnorm p (f v) t := by
  rw [exponentialChartInFrame_eq_exp B f ht, map_smul, expMapIntrinsic_def,
    intrinsicGeodesic_smul]

/-- The actual chart axis agrees locally with the intrinsic geodesic at any
time whose radial point lies in the genuine open source. -/
theorem exponentialChartInFrame_axis_eventuallyEq
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {p : M} (B : ExponentialInverseBranch g hEnorm p)
    (f : E ≃L[ℝ] TangentSpace I p) (v : E) {t : ℝ}
    (ht : t • v ∈ (exponentialChartInFrame B f).source) :
    (fun s : ℝ => exponentialChartInFrame B f (s • v)) =ᶠ[𝓝 t]
      intrinsicGeodesic g hEnorm p (f v) := by
  have hs : ∀ᶠ s : ℝ in 𝓝 t, s • v ∈ (exponentialChartInFrame B f).source :=
    ((exponentialChartInFrame B f).open_source.preimage (by fun_prop)).mem_nhds ht
  filter_upwards [hs] with s hsource
  exact exponentialChartInFrame_axis B f v hsource

private theorem exponentialChartInFrame_axis_germ
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {p : M} (B : ExponentialInverseBranch g hEnorm p)
    (f : E ≃L[ℝ] TangentSpace I p) (h₀ : (0 : E) ∈ B.hom.source) (v : E) :
    (fun t : ℝ => exponentialChartInFrame B f (t • v)) =ᶠ[𝓝 0]
      intrinsicGeodesic g hEnorm p (f v) := by
  have hlin : Continuous (fun t : ℝ => t • v) := continuous_id.smul continuous_const
  have hs : ∀ᶠ t in 𝓝 (0 : ℝ), t • v ∈ (exponentialChartInFrame B f).source :=
    hlin.continuousAt.preimage_mem_nhds
      (by simpa only [zero_smul] using
        (exponentialChartInFrame B f).open_source.mem_nhds (exponentialChartInFrame_zero_mem B f h₀))
  filter_upwards [hs] with t ht
  exact exponentialChartInFrame_axis B f v ht

/-- The chart axis satisfies the original geodesic equation at zero. -/
theorem exponentialChartInFrame_axis_geodesic
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {p : M} (B : ExponentialInverseBranch g hEnorm p)
    (f : E ≃L[ℝ] TangentSpace I p) (h₀ : (0 : E) ∈ B.hom.source) (v : E) :
    Geodesic.HasGeodesicEquationAt g (fun t : ℝ => exponentialChartInFrame B f (t • v)) 0 := by
  have heq := exponentialChartInFrame_axis_germ B f h₀ v
  exact Geodesic.HasGeodesicEquationAt.congr_of_eventuallyEq_at heq.self_of_nhds heq
    (intrinsicGeodesic_isGeodesic g hEnorm p (f v) 0)

/-- The actual center differential is the prescribed tangent frame. -/
theorem exponentialChartInFrame_mfderiv_zero
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {p : M} (B : ExponentialInverseBranch g hEnorm p)
    (f : E ≃L[ℝ] TangentSpace I p) (h₀ : (0 : E) ∈ B.hom.source) (v : E) :
    HEq (mfderiv 𝓘(ℝ, E) I (exponentialChartInFrame B f) 0
      ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) 0).symm v)) (f v) := by
  have hsrc : (0 : ℝ) • v ∈ (exponentialChartInFrame B f).source := by
    simpa only [zero_smul] using exponentialChartInFrame_zero_mem B f h₀
  have hc := coordinateVectorField_axis_velocity (exponentialChartInFrame B f) v hsrc
  rw [coordinateVectorField_apply (exponentialChartInFrame B f) v hsrc] at hc
  have heq := exponentialChartInFrame_axis_germ B f h₀ v
  have hv : (mfderiv 𝓘(ℝ, ℝ) I
      (fun t : ℝ => exponentialChartInFrame B f (t • v)) 0 (1 : ℝ) : E) = (f v : E) := by
    rw [heq.mfderiv_eq]
    exact intrinsicGeodesic_mfderiv_zero g hEnorm p (f v)
  apply heq_of_eq
  change (mfderiv 𝓘(ℝ, ℝ) I
      (fun t : ℝ => exponentialChartInFrame B f (t • v)) 0 (1 : ℝ) : E) =
    (mfderiv 𝓘(ℝ, E) I (exponentialChartInFrame B f) ((0 : ℝ) • v)) v at hc
  rw [zero_smul] at hc
  change (mfderiv 𝓘(ℝ, E) I (exponentialChartInFrame B f) (0 : E)) v = f v
  exact hc.symm.trans hv

/-- The constructed coordinate field has the prescribed center value. -/
theorem exponentialChartInFrame_vectorField_center
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {p : M} (B : ExponentialInverseBranch g hEnorm p)
    (f : E ≃L[ℝ] TangentSpace I p) (h₀ : (0 : E) ∈ B.hom.source) (v : E) :
    HEq (coordinateVectorField (exponentialChartInFrame B f) v (exponentialChartInFrame B f 0))
      (f v) := by
  have h := coordinateVectorField_apply (exponentialChartInFrame B f) v
    (exponentialChartInFrame_zero_mem B f h₀)
  exact (heq_of_eq h).trans (exponentialChartInFrame_mfderiv_zero B f h₀ v)

open DifferentialGeometry.Geometry.Connection

/-- The constructed chart fields have zero diagonal Levi-Civita correction. -/
theorem exponentialChartInFrame_leviCivita_self_zero
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {p : M} (B : ExponentialInverseBranch g hEnorm p)
    (f : E ≃L[ℝ] TangentSpace I p) (h₀ : (0 : E) ∈ B.hom.source) (v : E) :
    let Φ := exponentialChartInFrame B f
    LeviCivita g (coordinateVectorField Φ v) (Φ 0)
      (coordinateVectorField Φ v (Φ 0)) = (0 : E) := by
  exact coordinateVectorField_leviCivita_self_eq_zero_at_zero (I := I) g
    (exponentialChartInFrame B f) v (exponentialChartInFrame_zero_mem B f h₀)
    (exponentialChartInFrame_axis_geodesic B f h₀ v)

/-- Construct a smooth intrinsic chart in any supplied tangent frame. -/
theorem exists_prescribedFrame_exponential_chart
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (p : M) (f : E ≃L[ℝ] TangentSpace I p) :
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      (0 : E) ∈ Φ.source ∧ Φ 0 = p ∧
      (∀ v ∈ Φ.source, Φ v = expMapIntrinsic g hEnorm p (f v)) ∧
      (∀ v : E, HEq (mfderiv 𝓘(ℝ, E) I Φ 0
        ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) 0).symm v)) (f v)) ∧
      (∀ v : E, LeviCivita g (coordinateVectorField Φ v) (Φ 0)
        (coordinateVectorField Φ v (Φ 0)) = (0 : E)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨B, h₀⟩ := exists_exponentialInverseBranch_zero_mem g hEnorm p
  exact ⟨exponentialChartInFrame B f, exponentialChartInFrame_zero_mem B f h₀,
    exponentialChartInFrame_zero B f h₀, fun _ hv => exponentialChartInFrame_eq_exp B f hv,
    exponentialChartInFrame_mfderiv_zero B f h₀, exponentialChartInFrame_leviCivita_self_zero B f h₀⟩

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [T2Space M] [SigmaCompactSpace M] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)] in
private theorem metric_inner_eq_of_heq (g : SmoothRiemannianMetric I M)
    {x y : M} (h : x = y) (u v : TangentSpace I x) (u' v' : TangentSpace I y)
    (hu : HEq u u') (hv : HEq v v') : g.inner x u v = g.inner y u' v' := by
  subst y
  rw [eq_of_heq hu, eq_of_heq hv]

/-- Center pairings use the same original metric and supplied tangent frame. -/
theorem exponentialChartInFrame_inner_center
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g}
    {p : M} (B : ExponentialInverseBranch g hEnorm p)
    (f : E ≃L[ℝ] TangentSpace I p) (h₀ : (0 : E) ∈ B.hom.source) (v w : E) :
    g.inner (exponentialChartInFrame B f 0)
      (coordinateVectorField (exponentialChartInFrame B f) v (exponentialChartInFrame B f 0))
      (coordinateVectorField (exponentialChartInFrame B f) w (exponentialChartInFrame B f 0)) =
      g.inner p (f v) (f w) := by
  exact metric_inner_eq_of_heq g (exponentialChartInFrame_zero B f h₀) _ _ _ _
    (exponentialChartInFrame_vectorField_center B f h₀ v)
    (exponentialChartInFrame_vectorField_center B f h₀ w)

/-- Construct the actual positive-ball chart, prescribed center frame and correction. -/
theorem exists_prescribedFrame_exponential_ball_chart
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (p : M) (f : E ≃L[ℝ] TangentSpace I p) :
    ∃ r : ℝ, 0 < r ∧ ∃ Φ : PartialDiffeomorph 𝓘(ℝ, E) I E M ∞,
      Φ.source = Metric.ball 0 r ∧ Φ 0 = p ∧
      (∀ v ∈ Φ.source, Φ v = expMapIntrinsic g hEnorm p (f v)) ∧
      (∀ v : E, HEq (mfderiv 𝓘(ℝ, E) I Φ 0
        ((tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, E)) 0).symm v)) (f v)) ∧
      (∀ v : E, LeviCivita g (coordinateVectorField Φ v) (Φ 0)
        (coordinateVectorField Φ v (Φ 0)) = (0 : E)) ∧
      (∀ v w : E, g.inner (Φ 0) (coordinateVectorField Φ v (Φ 0))
        (coordinateVectorField Φ w (Φ 0)) = g.inner p (f v) (f w)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨B, h₀⟩ := exists_exponentialInverseBranch_zero_mem g hEnorm p
  let Φ := exponentialChartInFrame B f
  have hΦ₀ : (0 : E) ∈ Φ.source := exponentialChartInFrame_zero_mem B f h₀
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (Φ.open_source.mem_nhds hΦ₀)
  let Ψ := restrictChart Φ (Metric.ball 0 r) Metric.isOpen_ball
  refine ⟨r, hr, Ψ, inter_eq_right.mpr hsub, exponentialChartInFrame_zero B f h₀,
    ?_, exponentialChartInFrame_mfderiv_zero B f h₀,
    exponentialChartInFrame_leviCivita_self_zero B f h₀,
    exponentialChartInFrame_inner_center B f h₀⟩
  intro v hv
  exact exponentialChartInFrame_eq_exp B f hv.1

end IntrinsicMetricNorm

end IndexTheory.SpinCIndex
