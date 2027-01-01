/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingBallCurvatureTransfer
import RicciFlow.VolumeDichotomy.SpatialVolumeTransfer
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.LocalPullback

/-! # Exact transfer of curvature mass from an open comparison region to its image -/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Measure DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E H M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

omit [T2Space M] in
private theorem chartRegionSigmaCompact (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    [IsManifold I ∞ M] (U : Opens M) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (Geometry.isSigmaCompact_of_isOpen I U.isOpen)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The capture set is measurable even when the partial chart has no regularity
outside its source. -/
theorem closedChart_preimage_measurable (Φ : PartialDiffeomorph I I M N ∞) (U : Opens M)
    (hU : (U : Set M) ⊆ Φ.source) {P : Set N} (hP : MeasurableSet P) :
    MeasurableSet ((U : Set M) ∩ (Φ : M → N) ⁻¹' P) := by
  let e : MeasurableEmbedding (Subtype.val : U → M) :=
    U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hf : Continuous (fun x : U => Φ (x : M)) :=
    continuousOn_iff_continuous_domRestrict.mp (Φ.contMDiffOn_toFun.continuousOn.mono hU)
  have heq : (Subtype.val : U → M) '' ((fun x : U => Φ (x : M)) ⁻¹' P) =
      (U : Set M) ∩ (Φ : M → N) ⁻¹' P := by
    ext x
    exact ⟨fun ⟨u,hu,hx⟩ => hx ▸ ⟨u.property,hu⟩, fun hx => ⟨⟨x,hx.1⟩,hx.2,rfl⟩⟩
  rw [← heq]
  exact e.measurableSet_image.mpr (hP.preimage hf.measurable)

omit [I.Boundaryless] [SigmaCompactSpace M] in
private theorem curvature_mass_norm_zero (g : SmoothRiemannianMetric I M) (x : M) :
    curvDerivNorm 0 g x = riemannNorm g x := by
  rw [curvDerivNorm,curvDerivNormSq,curvCovDeriv_normSq_eq]
  rfl

/-- Exact curvature mass on the preimage of an arbitrary measurable estimate region of
the closed source, inside an open chart agreement domain. -/
theorem comparisonSetCurvatureMass_eq_chart_preimage
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric I N)
    (Φ : PartialDiffeomorph I I M N ∞) (U : Opens M) (hU : (U : Set M) ⊆ Φ.source)
    (hmet : ∀ x ∈ U, ∀ v w : TangentSpace I x,
      g.inner x v w = h.inner (Φ x) (mfderiv I I (Φ : M → N) x v) (mfderiv I I (Φ : M → N) x w))
    (P : Set N) (hP : MeasurableSet P) (ε : ℝ) :
    comparisonSetCurvatureMass g ((U : Set M) ∩ (Φ : M → N) ⁻¹' P) ε =
      comparisonSetCurvatureMass h (((Φ : M → N) '' (U : Set M)) ∩ P) ε := by
  let V : Opens N := ⟨(Φ : M → N) '' (U : Set M), image_opens_isOpen Φ hU⟩
  let _ : SigmaCompactSpace U := chartRegionSigmaCompact I U
  let _ : SigmaCompactSpace V := chartRegionSigmaCompact I V
  let _ : MeasurableSpace U := borel U
  let _ : BorelSpace U := ⟨rfl⟩
  let _ : MeasurableSpace V := borel V
  let _ : BorelSpace V := ⟨rfl⟩
  let e : U ≃ₘ⟮I,I⟯ V := PartialDiffeomorph.toOpensDiffeo Φ hU
  have hmetric : g.restrictOpen U = Diffeomorph.pullbackMetric (h.restrictOpen V) e := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [Diffeomorph.pullbackMetric_inner,SmoothRiemannianMetric.restrictOpen_inner,
      SmoothRiemannianMetric.restrictOpen_inner]
    dsimp only [e]
    rw [PartialDiffeomorph.mfderiv_toOpensDiffeo,PartialDiffeomorph.mfderiv_toOpensDiffeo]
    exact hmet x x.property _ _
  have hcurv (x : U) : riemannNorm g x = riemannNorm h (e x) := by
    have hh := curvDerivNorm_eq_of_local_pullback g h Φ U hU hmet 0 x
    exact (curvature_mass_norm_zero g x).symm.trans (hh.trans
      (curvature_mass_norm_zero h (Φ (x : M))))
  let A := (U : Set M) ∩ (Φ : M → N) ⁻¹' P
  let D := (V : Set N) ∩ P
  have hA := closedChart_preimage_measurable Φ U hU hP
  have hD : MeasurableSet D := V.isOpen.measurableSet.inter hP
  have ha := setLIntegral_restrictOpen g U hA inter_subset_left
    (fun x => ENNReal.ofReal (riemannNorm g x ^ (2-ε)))
  have hd := setLIntegral_restrictOpen h V hD inter_subset_left
    (fun y => ENNReal.ofReal (riemannNorm h y ^ (2-ε)))
  have he : MeasurableEmbedding (e.symm : V → U) := e.symm.toHomeomorph.measurableEmbedding
  change (∫⁻ x in A, _ ∂_) = (∫⁻ y in D, _ ∂_)
  rw [← ha,← hd,hmetric,riemannianVolumeMeasure_pullback,he.restrict_map,he.lintegral_map]
  have hs : (e.symm : V → U) ⁻¹' ((Subtype.val : U → M) ⁻¹' A) = (Subtype.val : V → N) ⁻¹' D := by
    ext y
    have he' : Φ (e.symm y : M) = (y : N) := congrArg Subtype.val (e.apply_symm_apply y)
    change ((e.symm y : M) ∈ U ∧ Φ (e.symm y : M) ∈ P) ↔ (y : N) ∈ V ∧ (y : N) ∈ P
    rw [he']
    simp only [(e.symm y).property,y.property,true_and]
  rw [hs]
  apply setLIntegral_congr_fun (hD.preimage continuous_subtype_val.measurable)
  intro y _
  exact congrArg (fun z : ℝ => ENNReal.ofReal (z ^ (2-ε))) (by
    simpa only [e.apply_symm_apply] using hcurv (e.symm y))

end RicciFlow.VolumeDichotomy
