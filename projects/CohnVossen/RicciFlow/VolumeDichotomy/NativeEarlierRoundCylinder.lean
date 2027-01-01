/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.NativeEarlierAncient
import RicciFlow.VolumeDichotomy.RecoveredFactor
import RicciFlow.VolumeDichotomy.SpatialScalarNaturality
import RicciFlow.VolumeDichotomy.RoundFlatCurvature
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Solutions.PointedPullback
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CrossModelCurvatureTransport
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.TerminalSurfaceProductModelTransport
import DifferentialGeometry.Geometry.Metric.UniversalCover.CurvatureDerivatives
import DifferentialGeometry.Geometry.Curvature.ModelChange
import DifferentialGeometry.Geometry.Metric.UniversalCover.CylinderDescent

/-! # Earlier-time round-cylinder rigidity in the actual Morse manifold model -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Riemannian.Topology
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood
open DifferentialGeometry.Topology.Morse
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy

section RankNaturality
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]

/-- Rank one in the nonnegative three-dimensional branch is preserved by actual
cross-model pullback. No coordinate or frame identification is required. -/
theorem rankOne_pullbackMetricCross
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N) (x : M)
    (hE : Module.finrank ℝ E = 3) (hF : Module.finrank ℝ F = 3)
    (hc : metricAlgebraicCurvatureTensorAt g (Φ x) ∈ algebraicCurvatureOperatorNonnegativeCone)
    (hr : Module.finrank ℝ (curvatureOperatorImageAt g (Φ x)
      (metricAlgebraicCurvatureTensorAt g (Φ x))) = 1) :
    Module.finrank ℝ (curvatureOperatorImageAt (Diffeomorph.pullbackMetricCross g Φ) x
      (metricAlgebraicCurvatureTensorAt (Diffeomorph.pullbackMetricCross g Φ) x)) = 1 := by
  have hp := metricScalarAt_pos_of_mem_nonnegativeCone_of_curvatureOperator_rank_one
    hF g (Φ x) hc hr
  have hc' := metricCurvatureOperatorNonnegative_pullbackCross g Φ x hc
  have hp' : 0 < metricScalarAt (Diffeomorph.pullbackMetricCross g Φ) x := by
    simpa only [metricScalar_cross] using hp
  apply (curvature_rank_one_iff_normSq_eq_scalar_sq_normed _ x hE hc' hp').mpr
  rw [metricRmNormSq_pullbackCross, metricScalar_cross]
  exact (curvature_rank_one_iff_normSq_eq_scalar_sq_normed g (Φ x) hF hc hp).mp hr
end RankNaturality

local notation "SphereTwo" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
private theorem real_flat_inner (r a c : ℝ) :
    (flatModelMetric ℝ).inner r a c = a*c := by
  change inner ℝ a c = a*c
  rw [RCLike.inner_apply]
  simp
  ring

private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (MorseModel 3) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
private local instance : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
omit [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] in
private theorem earlier_lpc (J : ModelWithCorners ℝ (MorseModel 3) H) [J.Boundaryless] :
    LocallyPathConnectedSpace M := by
  let _ : LocallyPathConnectedSpace H := J.toHomeomorph.isOpenEmbedding.locallyPathConnectedSpace
  exact ChartedSpace.locallyPathConnectedSpace H M
omit [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] in
private theorem earlier_slsc (J : ModelWithCorners ℝ (MorseModel 3) H) [J.Boundaryless]
    [IsManifold J ∞ M] : SemilocallySimplyConnectedSpace M :=
  manifold_semilocallySimplyConnectedSpace (I := J) (M := M)

set_option backward.isDefEq.respectTransparency false in
/-- The classification applies at every strictly interior terminal slice of an
ordinary ancient flow. All completeness, curvature, rank and noncollapse input
is restricted to the past of that chosen slice. The output metric equality is
on the universal cover of the original manifold and original Morse model. -/
theorem roundCylinder_of_native_ancient_rankOne
    (q : ℝ → SmoothRiemannianMetric I M) {τ s : ℝ}
    (hq : RicciFlow.Geometry.IsRicciFlowOn q (Iio τ)) (hs : s < τ) (o : M)
    (hc : ∀ t ≤ s, DifferentialGeometry.RiemannianMetricComplete (q t))
    (hcone : ∀ t ≤ s, ∀ x,
      metricAlgebraicCurvatureTensorAt (q t) x ∈ algebraicCurvatureOperatorNonnegativeCone)
    (hrank : ∀ t ≤ s, ∀ x, Module.finrank ℝ (curvatureOperatorImageAt (q t) x
      (metricAlgebraicCurvatureTensorAt (q t) x)) = 1)
    (hslab : ∀ a b : ℝ, b ≤ s → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x,
      metricScalarAt (q t) x ≤ C)
    {κ : ℝ} (hk : 0 < κ) (hnc : ∀ t ≤ s, SpatialScalarNoncollapse (q t) κ) :
    let _ : LocallyPathConnectedSpace M := earlier_lpc (M := M) I
    let _ : SemilocallySimplyConnectedSpace M := earlier_slsc (M := M) I
    let _ : Inhabited M := ⟨o⟩
    ∃ T : ℝ, ∃ hT : s < T,
      ∃ Ψ : (SphereTwo × ℝ) ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ, ℝ), I⟯ UniversalCover M,
        ∀ (t : ℝ) (ht : t ≤ s),
          Diffeomorph.pullbackMetricCross (UniversalCover.liftedMetric (q t)) Ψ =
            (scaleMetric (2 * (T - t)) (by have := hT; linarith)
              (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))).prod (flatModelMetric ℝ) := by
  let _ : LocallyPathConnectedSpace M := earlier_lpc (M := M) I
  let _ : SemilocallySimplyConnectedSpace M := earlier_slsc (M := M) I
  let _ : Inhabited M := ⟨o⟩
  let e := DifferentialGeometry.Topology.Morse.morseModelEuclideanModelEquiv 3
  let J := I.transContinuousLinearEquiv e
  let Φ := (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e).symm
  let F : PointedFlowData (I := J) ancientTimeInterval :=
    { M := M
      topology := inferInstance
      charted := inferInstance
      smooth := inferInstance
      sigmaCompact := inferInstance
      t2 := inferInstance
      t2TangentBundle := inferInstance
      basepoint := o
      S := (nativeEarlierAncientSolution q s).pullback Φ
      isSolution := (nativeEarlierAncientSolution_isSolutionOn hq hs).pullback
        (nativeEarlierAncientSolution q s) Φ }
  have hdM : Module.finrank ℝ (MorseModel 3) = 3 := by simp [MorseModel]
  have hdE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hmet (t : ℝ) : F.S.base.metric t = (q (s + t)).transContinuousLinearEquiv e := rfl
  have hcone' (t : ℝ) (ht : t ≤ 0) (x : M) :
      metricAlgebraicCurvatureTensorAt (F.S.base.metric t) x ∈
        algebraicCurvatureOperatorNonnegativeCone := by
    exact metricCurvatureOperatorNonnegative_pullbackCross (q (s+t)) Φ x
      (hcone (s+t) (by linarith) (Φ x))
  have hrank' (t : ℝ) (ht : t ≤ 0) (x : M) :
      Module.finrank ℝ (curvatureOperatorImageAt (F.S.base.metric t) x
        (metricAlgebraicCurvatureTensorAt (F.S.base.metric t) x)) = 1 := by
    exact rankOne_pullbackMetricCross (q (s+t)) Φ x hdE hdM
      (hcone (s+t) (by linarith) (Φ x)) (hrank (s+t) (by linarith) (Φ x))
  have hnc' (t : ℝ) (ht : t ≤ 0) : SpatialScalarNoncollapse (F.S.base.metric t) κ :=
    SpatialScalarNoncollapse.pullbackMetricCross (q (s+t)) Φ (by rw [hdM,hdE])
      (hnc (s+t) (by linarith))
  have hslab' (a b : ℝ) (hb : b ≤ 0) : ∃ C : ℝ,
      ∀ t ∈ Icc a b, ∀ x : M, F.rmNormSq t x ≤ C := by
    obtain ⟨K,hK⟩ := hslab (s+a) (s+b) (by linarith)
    refine ⟨(max K 0)^2, fun t ht x => ?_⟩
    have ht0 : t ≤ 0 := ht.2.trans hb
    have hp := metricScalarAt_pos_of_mem_nonnegativeCone_of_curvatureOperator_rank_one
      hdE (F.S.base.metric t) x (hcone' t ht0 x) (hrank' t ht0 x)
    have he := (curvature_rank_one_iff_normSq_eq_scalar_sq_normed
      (F.S.base.metric t) x hdE (hcone' t ht0 x) hp).mp (hrank' t ht0 x)
    have hbS : metricScalarAt (F.S.base.metric t) x ≤ max K 0 := by
      rw [hmet,metricScalarAt_transContinuousLinearEquiv]
      exact (hK (s+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩ x).trans (le_max_left _ _)
    change normSq0S (F.S.base.metric t) x 4 (metricRm04At (F.S.base.metric t) x) ≤ _
    rw [he]
    exact pow_le_pow_left₀ hp.le hbS 2
  have hFcone (t : ℝ) (ht : t ≤ 0) : PointedFlowNonnegativeCurvatureOperator F t := by
    intro x n c v w
    have hh := mem_algebraicCurvatureOperatorNonnegativeCone.mp (hcone' t ht x) n c v w
    simpa only [algebraicCurvatureOperatorQuadraticEval,metricAlgebraicCurvatureTensorAt,
      tensor04StandardAt,SolutionFamily.rm04,metricRm04_apply] using hh
  have hFnc : PointedFlowNoncollapsedAllScales F κ := by
    intro time B
    exact scalar_noncollapse_to_native_rankOne F.S hdE hk hcone' hrank' hnc' time B
  have hFc (t : ℝ) (ht : t ≤ 0) : MetricComplete (F.atTime t) :=
    (DifferentialGeometry.RiemannianMetricComplete.pullbackCross (q (s+t)) Φ
      (hc (s+t) (by linarith))).complete
  obtain ⟨T,hT,Ψ,hΨ⟩ := roundCylinder_of_recovered_rankOne F hdE
    (inferInstance : ConnectedSpace M) hFc hFcone hslab' hk hFnc o (hrank' 0 le_rfl o)
  let Ψ₀ := Ψ.trans
    (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I (UniversalCover M) e).symm
  refine ⟨s+T,by linarith,Ψ₀,fun t ht => ?_⟩
  have hpb : Diffeomorph.pullbackMetricCross
      (UniversalCover.liftedMetric (I := J) (F.S.base.metric (t-s))) Ψ =
      (scaleMetric (2*((s+T)-t)) (by linarith)
        (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))).prod (flatModelMetric ℝ) := by
    apply SmoothRiemannianMetric.ext_inner
    rintro ⟨x,r⟩ ⟨v,a⟩ ⟨w,c⟩
    rw [Diffeomorph.pullbackMetricCross_inner,SmoothRiemannianMetric.prod_inner,
      scaleMetric_inner]
    rw [real_flat_inner]
    have hh := hΨ (t-s) (by linarith) x r v w a c
    rw [SolutionOn.family_metric] at hh
    convert hh using 1; ring
  rw [show F.S.base.metric (t-s) = (q t).transContinuousLinearEquiv e by
    rw [hmet,show s+(t-s)=t by ring]] at hpb
  change Diffeomorph.pullbackMetricCross _ (Ψ.trans _) = _
  rw [← Diffeomorph.pullbackMetricCross_trans,
    UniversalCover.liftedMetric_transContinuousLinearEquiv_symm]
  exact hpb

/-- Projecting the genuine round-cylinder universal-cover isometry gives a
surjective local isometry onto the original terminal slice. -/
theorem exists_local_roundCylinder_of_native_ancient_rankOne
    (q : ℝ → SmoothRiemannianMetric I M) {τ s : ℝ}
    (hq : RicciFlow.Geometry.IsRicciFlowOn q (Iio τ)) (hs : s < τ) (o : M)
    (hc : ∀ t ≤ s, DifferentialGeometry.RiemannianMetricComplete (q t))
    (hcone : ∀ t ≤ s, ∀ x,
      metricAlgebraicCurvatureTensorAt (q t) x ∈ algebraicCurvatureOperatorNonnegativeCone)
    (hrank : ∀ t ≤ s, ∀ x, Module.finrank ℝ (curvatureOperatorImageAt (q t) x
      (metricAlgebraicCurvatureTensorAt (q t) x)) = 1)
    (hslab : ∀ a b : ℝ, b ≤ s → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x,
      metricScalarAt (q t) x ≤ C)
    {κ : ℝ} (hk : 0 < κ) (hnc : ∀ t ≤ s, SpatialScalarNoncollapse (q t) κ) :
    ∃ c : ℝ, ∃ hc : 0 < c, ∃ φ : SphereTwo × ℝ → M,
      ∃ hφ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ,ℝ)) I ∞ φ,
        Function.Surjective φ ∧ localPullMetric (q s) φ hφ =
          (scaleMetric c hc (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))).prod
            (euclideanMetric (E := ℝ)) := by
  let _ : LocallyPathConnectedSpace M := earlier_lpc (M := M) I
  let _ : SemilocallySimplyConnectedSpace M := earlier_slsc (M := M) I
  let _ : Inhabited M := ⟨o⟩
  obtain ⟨T,hT,Ψ,hΨ⟩ := roundCylinder_of_native_ancient_rankOne q hq hs o hc hcone hrank
    hslab hk hnc
  let φ : SphereTwo × ℝ → M := fun z => UniversalCover.proj (Ψ z)
  have hφ : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ,ℝ)) I ∞ φ :=
    isLocalDiffeomorph_comp (UniversalCover.proj_localDiffeo (I := I) (M := M))
      Ψ.isLocalDiffeomorph
  refine ⟨2*(T-s),by linarith,φ,hφ,?_,?_⟩
  · let _ : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
    intro y
    let y' : UniversalCover M := ⟨y,⟦PathConnectedSpace.somePath default y⟧⟩
    obtain ⟨z,hz⟩ := Ψ.surjective y'
    exact ⟨z,congrArg UniversalCover.proj hz⟩
  · apply SmoothRiemannianMetric.ext_inner
    intro z v w
    rw [localPullMetric_inner]
    change (q s).inner (UniversalCover.proj (Ψ z))
      (mfderiv _ _ (fun z => UniversalCover.proj (Ψ z)) z v)
      (mfderiv _ _ (fun z => UniversalCover.proj (Ψ z)) z w) = _
    rw [cylinderCover_projection_inner]
    exact congrArg (fun g : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ,ℝ)) (SphereTwo × ℝ) =>
      g.inner z v w) (hΨ s le_rfl)

/-- Actual positive-order covariant curvature norms vanish on every original
terminal-slice point, by the surjective local round-cylinder realization. -/
theorem curvDerivNorm_native_ancient_rankOne_eq_zero
    (q : ℝ → SmoothRiemannianMetric I M) {τ s : ℝ}
    (hq : RicciFlow.Geometry.IsRicciFlowOn q (Iio τ)) (hs : s < τ) (o : M)
    (hc : ∀ t ≤ s, DifferentialGeometry.RiemannianMetricComplete (q t))
    (hcone : ∀ t ≤ s, ∀ x,
      metricAlgebraicCurvatureTensorAt (q t) x ∈ algebraicCurvatureOperatorNonnegativeCone)
    (hrank : ∀ t ≤ s, ∀ x, Module.finrank ℝ (curvatureOperatorImageAt (q t) x
      (metricAlgebraicCurvatureTensorAt (q t) x)) = 1)
    (hslab : ∀ a b : ℝ, b ≤ s → ∃ C : ℝ, ∀ t ∈ Icc a b, ∀ x,
      metricScalarAt (q t) x ≤ C)
    {κ : ℝ} (hk : 0 < κ) (hnc : ∀ t ≤ s, SpatialScalarNoncollapse (q t) κ) (j : ℕ) (y : M) :
    curvDerivNorm (j+1) (q s) y = 0 := by
  obtain ⟨c,hc',φ,hφ,hsurj,hg⟩ := exists_local_roundCylinder_of_native_ancient_rankOne
    q hq hs o hc hcone hrank hslab hk hnc
  obtain ⟨z,rfl⟩ := hsurj y
  rw [← curvDerivNorm_localPullMetric (q s) φ hφ, hg,curvDerivNorm_prod_real,
    curvDerivNorm_scaleMetric]
  have hz : curvDerivNorm (j+1)
      (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)) z.1 = 0 := by
    unfold curvDerivNorm curvDerivNormSq
    rw [curvCovDeriv_round_eq_zero]
    change √(normSq0S _ z.1 (j+1+4) 0) = 0
    rw [(normSq0S_eq_zero_iff _ z.1 _ 0).mpr rfl,Real.sqrt_zero]
  rw [hz,zero_div]

end RicciFlow.VolumeDichotomy
