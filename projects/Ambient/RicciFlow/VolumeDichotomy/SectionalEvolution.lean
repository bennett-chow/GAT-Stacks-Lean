import RicciFlow.VolumeDichotomy.MinimumRayleighPrinciple
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.CurvatureOperatorSectionEvolution
import DifferentialGeometry.Geometry.Curvature.DimensionThree.ExteriorKyFan
import DifferentialGeometry.Geometry.Curvature.DimensionThree.ExteriorTracePullback
import DifferentialGeometry.Geometry.Connection.ModelNorm

/-! The local normalized-minimum principle for the genuine three-dimensional
Ricci-flow curvature operator, transported by the pinned Uhlenbeck isometry.
The trace-normalized endomorphism has trace S and minimum twice the sectional
minimum. Thus its normalized minimum is exactly lambda_min/(S/2). -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter Set DifferentialGeometry CovariantDerivative
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow
open scoped Bundle Manifold ContDiff Topology InnerProductSpace BigOperators
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
private local instance : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by decide)

/-- Pointwise trace bridge in an arbitrary actual metric isometry. -/
theorem minimumRayleigh_curvature_pullback_trace
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (hdim : Module.finrank ℝ W = 3)
    (g : SmoothRiemannianMetric I M) (x : M) (ι : W ≃L[ℝ] TangentSpace I x)
    (hmetric : ∀ v w, g.inner x (ι v) (ι w) = inner ℝ v w) :
    let T := (metricRm04At g x).compContinuousLinearMap (fun _ => ι.toContinuousLinearMap)
    let hT := (mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)).compContinuousLinearMap
        ι.toContinuousLinearMap
    LinearMap.trace ℝ (⋀[ℝ]^2 W)
      (exteriorPower.traceNormalizedCurvatureEndomorphism T hT).toLinearMap =
        metricScalarAt g x := by
  intro T hT
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hdim)
  let b' := b.toBasis.map ι.toLinearEquiv
  have horth : OrthonormalBasisAt g x b' := by
    intro i j
    simpa only [b', Module.Basis.map_apply, OrthonormalBasis.coe_toBasis,
      ContinuousLinearEquiv.coe_toLinearEquiv, delta3] using
      (hmetric (b i) (b j)).trans (b.inner_eq_ite i j)
  rw [LinearMap.trace_eq_matrix_trace ℝ (curvatureBivectorBasis b).toBasis,
    traceNormalizedCurvatureEndomorphism_toMatrix]
  have hmatrix : (fun i j : Fin 3 => 2 * T ![b (bivectorIndex3 i).1,
      b (bivectorIndex3 i).2, b (bivectorIndex3 j).2, b (bivectorIndex3 j).1]) =
      traceNormalizedMetricCurvatureOperatorMatrixAt g x b' := by
    ext i j
    rfl
  rw [hmatrix]
  exact traceNormalizedMetricCurvatureOperatorMatrixAt_trace_eq_metricScalarAt g x b' horth

section Flow
variable [I.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ y, NormedAddCommGroup (V y)] [∀ y, InnerProductSpace ℝ (V y)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

set_option maxHeartbeats 800000 in
-- Official elaboration of the exterior-square bundle jets needs more than the default budget.
/-- The genuine curvature operator of a local three-dimensional Ricci flow
cannot have a negative normalized least eigenvalue at a backward local minimum.
The supplied initial isometry is a smooth bundle frame, not an evolution or
curvature inequality; the pinned Uhlenbeck theorem produces the evolution. -/
theorem minimumRayleigh_curvature_normalized_min_nonneg
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {J : Set ℝ} (hJopen : IsOpen J) (hJ : J.OrdConnected) (h0 : (0 : ℝ) ∈ J)
    (hJD : J ⊆ D.regular) (hdim : Module.finrank ℝ F = 3)
    (ι₀ : ∀ y, V y ≃L[ℝ] TangentSpace I y)
    (hι₀ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun y => TotalSpace.mk' (F →L[ℝ] E) y (ι₀ y).toContinuousLinearMap))
    (hmetric₀ : ∀ y u v, (S.family.metric 0).inner y (ι₀ y u) (ι₀ y v) = inner ℝ u v)
    (x : M) {a m : ℝ} (ha : a < 0)
    (hscalar : 0 < metricScalarAt (S.family.metric 0) x)
    (htouch : 2 * leastCurvatureOperatorEigenvalueAt (S.family.metric 0) x
      (metricAlgebraicCurvatureTensorAt (S.family.metric 0) x) =
        m * metricScalarAt (S.family.metric 0) x)
    (hlower : ∀ᶠ p : ℝ × M in 𝓝[Icc a 0 ×ˢ (univ : Set M)] (0, x),
      m * metricScalarAt (S.family.metric p.1) p.2 ≤
        2 * leastCurvatureOperatorEigenvalueAt (S.family.metric p.1) p.2
          (metricAlgebraicCurvatureTensorAt (S.family.metric p.1) p.2)) : 0 ≤ m := by
  let _ : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
  let _ := Bundle.ExteriorPower.totalSpaceTopology F V 2
  let _ := Bundle.ExteriorPower.fiberBundle F V 2
  let _ := Bundle.ExteriorPower.vector_bundle F V 2
  let _ := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
  let _ := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := ∞) F V 2
  let _ : ∀ y, FiniteDimensional ℝ (⋀[ℝ]^2 (V y)) := fun y => inferInstance
  obtain ⟨ι, _hinit, hm, A, hA, hsym, _hAsmooth, _hAcont, hevol⟩ :=
    exists_uhlenbeck_curvatureOperator_sections_evolution (F := F) (V := V)
      S hS hJ h0 hJD hdim ι₀ hι₀ hmetric₀
  obtain ⟨cov, hcovsmooth, hcovmetric, hcovPDE⟩ := hevol 0 h0
  let _ : ContMDiffCovariantDerivative cov ∞ := hcovsmooth
  have hdim2 : Module.finrank ℝ (⋀[ℝ]^2 F) = 3 := by
    rw [exteriorPower.finrank_eq, hdim]
    norm_num
  have htr (t : ℝ) (ht : t ∈ J) (y : M) :
      LinearMap.trace ℝ (⋀[ℝ]^2 (V y)) (A t y).toLinearMap =
        metricScalarAt (S.family.metric t) y := by
    rw [hA t ht y]
    exact minimumRayleigh_curvature_pullback_trace
      ((VectorBundle.finrank_eq ℝ F V y).trans hdim)
      (S.family.metric t) y (ι t y) (hm t ht y)
  have hmin (t : ℝ) (ht : t ∈ J) (y : M) :
      (hsym t y).lowerKyFanSum 1 =
        2 * leastCurvatureOperatorEigenvalueAt (S.family.metric t) y
          (metricAlgebraicCurvatureTensorAt (S.family.metric t) y) := by
    have hh := traceNormalizedCurvatureEndomorphism_pullback_lowerKyFanSum_one
      ((VectorBundle.finrank_eq ℝ F V y).trans hdim)
      (S.family.metric t) y (metricAlgebraicCurvatureTensorAt (S.family.metric t) y)
      (ι t y) (hm t ht y)
    simp only [LinearMap.IsSymmetric.lowerKyFanSum_one_eq_iInf_rayleighQuotient] at hh ⊢
    have hAx := hA t ht y
    simp only [SolutionFamily.rm04, metricRm04_apply] at hAx
    rw [hAx]
    exact hh
  have hAt : HasDerivAt (fun t => A t x)
      (rawBundleEndomorphismConnLap (S.family.metric 0) cov (fun y => A 0 y) x +
        (curvatureOperatorReactionEndomorphism3 (A 0 x).toLinearMap).toContinuousLinearMap) 0 :=
    by
      have hp := hcovPDE x
      rw [HasDerivWithinAt, nhdsWithin_eq_nhds.mpr (hJopen.mem_nhds h0)] at hp
      exact hp
  apply minimumRayleigh_normalized_min_nonneg
    (flowG S) cov hcovmetric hdim2 A hsym x BoundarylessManifold.isInteriorPoint ha
    rfl hAt.differentiableAt hAt.deriv
  · rwa [htr 0 h0 x]
  · rw [hmin 0 h0 x, htr 0 h0 x]
    exact htouch
  · have hJnear : ∀ᶠ p : ℝ × M in 𝓝[Icc a 0 ×ˢ (univ : Set M)] (0, x), p.1 ∈ J :=
      (continuousAt_fst.eventually (hJopen.mem_nhds h0)).filter_mono inf_le_left
    filter_upwards [hlower, hJnear] with p hp hpJ
    rwa [htr p.1 hpJ p.2, hmin p.1 hpJ p.2]

end Flow

section InitialMetric
variable [I.Boundaryless]

private theorem minimumRayleigh_initialMetric
    {F : Type*} [oldNorm : NormedAddCommGroup F] [oldSpace : NormedSpace ℝ F]
    [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℝ (V y)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {J : Set ℝ} (hJopen : IsOpen J) (hJ : J.OrdConnected) (h0 : (0 : ℝ) ∈ J)
    (hJD : J ⊆ D.regular) (hdim : Module.finrank ℝ F = 3)
    (h : ContMDiffRiemannianMetric I ∞ F V)
    (ι₀ : ∀ y, V y ≃L[ℝ] TangentSpace I y)
    (hι₀ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun y => TotalSpace.mk' (F →L[ℝ] E) y (ι₀ y).toContinuousLinearMap))
    (hmetric₀ : ∀ y u v, (S.family.metric 0).inner y (ι₀ y u) (ι₀ y v) = h.inner y u v)
    (x : M) {a m : ℝ} (ha : a < 0)
    (hscalar : 0 < metricScalarAt (S.family.metric 0) x)
    (htouch : 2 * leastCurvatureOperatorEigenvalueAt (S.family.metric 0) x
      (metricAlgebraicCurvatureTensorAt (S.family.metric 0) x) =
        m * metricScalarAt (S.family.metric 0) x)
    (hlower : ∀ᶠ p : ℝ × M in 𝓝[Icc a 0 ×ˢ (univ : Set M)] (0, x),
      m * metricScalarAt (S.family.metric p.1) p.2 ≤
        2 * leastCurvatureOperatorEigenvalueAt (S.family.metric p.1) p.2
          (metricAlgebraicCurvatureTensorAt (S.family.metric p.1) p.2)) : 0 ≤ m := by
  let _ : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
  let sourceNorm : ∀ y, NormedAddCommGroup (V y) := fun y =>
    instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
  let _ : ∀ y, NormedAddCommGroup (V y) := sourceNorm
  let _ : ∀ y, SeminormedAddCommGroup (V y) :=
    fun y => (sourceNorm y).toSeminormedAddCommGroup
  let _ : ∀ y, InnerProductSpace ℝ (V y) := fun y => Bundle.instInnerProductSpaceReal y
  let _ : IsContMDiffRiemannianBundle I ∞ F V := ⟨h.inner, h.contMDiff, fun _ _ _ => rfl⟩
  let q := DifferentialGeometry.Tensor0SBundle.MetricFiberData.ofFiniteDimensional F
  have hιwithin := fun y =>
    (contMDiffWithinAt_hom_totalSpace_domain_model_metric_iff
      (IA := I) (IB := I) (F := E) (V := TangentSpace I) (W := V) q
      (n := ∞) (f := fun z => TotalSpace.mk' (F →L[ℝ] E) z (ι₀ z).toContinuousLinearMap)
      (s := Set.univ) (x := y)).mpr ((hι₀ y).contMDiffWithinAt (s := Set.univ))
  let vb := vector_bundle_model_metric (V := V) q
  let svb := contMDiffVectorBundle_model_metric (IB := I) (V := V) (n := ∞) q
  let rm := isContMDiffRiemannianBundle_model_metric (IB := I) (V := V) (n := ∞) q
  let _ : NormedAddCommGroup F := q.toNormedAddCommGroupOfTopology
  let _ : InnerProductSpace ℝ F :=
    @DifferentialGeometry.Tensor0SBundle.MetricFiberData.toInnerProductSpaceOfTopology
      F oldNorm.toAddCommGroup oldSpace.toModule
      _ _ (by let _ : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
              let _ : NormedSpace ℝ F := oldSpace
              infer_instance) _ _ q
  let _ : VectorBundle ℝ F V := vb
  let _ : ContMDiffVectorBundle ∞ F V I := svb
  let _ : IsContMDiffRiemannianBundle I ∞ F V := rm
  have hιnew : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun y => TotalSpace.mk' (F →L[ℝ] E) y (ι₀ y).toContinuousLinearMap) :=
    fun y => contMDiffWithinAt_univ.mp (hιwithin y)
  exact minimumRayleigh_curvature_normalized_min_nonneg (F := F) (V := V)
    S hS hJopen hJ h0 hJD hdim ι₀ hιnew hmetric₀ x ha hscalar htouch hlower

/-- Native local Ricci-flow version: there is no supplied frame, connection,
endomorphism, evolution equation or spectral smoothness hypothesis. -/
theorem minimumRayleigh_ricciFlow_normalized_min_nonneg
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3)
    {J : Set ℝ} (hJopen : IsOpen J) (hJ : J.OrdConnected) (h0 : (0 : ℝ) ∈ J)
    (hJD : J ⊆ D.regular) (x : M) {a m : ℝ} (ha : a < 0)
    (hscalar : 0 < metricScalarAt (S.family.metric 0) x)
    (htouch : 2 * leastCurvatureOperatorEigenvalueAt (S.family.metric 0) x
      (metricAlgebraicCurvatureTensorAt (S.family.metric 0) x) =
        m * metricScalarAt (S.family.metric 0) x)
    (hlower : ∀ᶠ p : ℝ × M in 𝓝[Icc a 0 ×ˢ (univ : Set M)] (0, x),
      m * metricScalarAt (S.family.metric p.1) p.2 ≤
        2 * leastCurvatureOperatorEigenvalueAt (S.family.metric p.1) p.2
          (metricAlgebraicCurvatureTensorAt (S.family.metric p.1) p.2)) : 0 ≤ m := by
  let _ : TopologicalSpace (TotalSpace (E →L[ℝ] E)
      (fun y : M => TangentSpace I y →L[ℝ] TangentSpace I y)) :=
    Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id ℝ)
      E (TangentSpace I) E (TangentSpace I)
  exact minimumRayleigh_initialMetric (F := E) (V := TangentSpace I)
    S hS hJopen hJ h0 hJD hdim (S.family.metric 0)
    (fun y => ContinuousLinearEquiv.refl ℝ (TangentSpace I y))
    (show ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y => TotalSpace.mk' (E →L[ℝ] E) y
        (ContinuousLinearMap.id ℝ (TangentSpace I y))) from
      (contMDiff_id : ContMDiff I I ∞ (fun y : M => y)).clm_bundle_id)
    (fun _ _ _ => rfl) x ha hscalar htouch hlower

end InitialMetric

end RicciFlow.VolumeDichotomy
