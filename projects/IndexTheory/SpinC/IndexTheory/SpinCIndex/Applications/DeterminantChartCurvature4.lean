import IndexTheory.SpinCIndex.Applications.DeterminantChartExpression4

/-! The actual cutoff curvature form on every full original bundle chart is the flat model form plus the exterior derivative of the constructed supported connection primitive. This is an analytic form identity; integral class identification and global gluing remain separate. -/

noncomputable section
open Bundle Set Filter Topology
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.DeterminantChartCurvature4
open IndexTheory.Index IndexTheory.Index.Spin4 DifferentialGeometry
open DeterminantLocalChart4 DeterminantAngularSmooth4 DeterminantGlobalAngular4
open DeterminantTotalSpaceGeometry4 DeterminantChartConnection4
open DeterminantAngularCutoff4 DeterminantCurvatureExtension4 DeterminantChartExpression4
open ProSuppliedConnectionConsumer
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (RA : SpinCFrameRegularity4 A g q)
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
local notation "IT" => I.prod 𝓘(ℝ, ℂ)

theorem localConnectionForm_chart_exterior (i : ι) :
    DifferentialForm.exteriorDerivative
      (DifferentialForm.pullback (Prod.fst : chartBase C i × ℂ → chartBase C i)
        contMDiff_fst (localConnectionForm A g q RA i)) =
      DifferentialForm.pullback (chartEmbedding C i) (chartEmbedding_contMDiff C i)
        (DifferentialForm.pullback (fun p : C.determinantCore.TotalSpace => p.proj)
          (projection_contMDiff C) (suppliedFirstChernForm g q hm hq A RA)) := by
  rw [← DifferentialForm.exteriorDerivative_pullback,
    localConnectionForm_exterior A g q RA hm hq,
    ← DifferentialForm.pullback_comp, ← DifferentialForm.pullback_comp]
  congr 1

theorem cutoffCurvatureForm_chart (i : ι) :
    DifferentialForm.pullback (chartEmbedding C i) (chartEmbedding_contMDiff C i)
      (cutoffCurvatureForm A g q RA hm hq) =
      DifferentialForm.pullback (Prod.snd : chartBase C i × ℂ → ℂ) contMDiff_snd
        ComplexCutoffForm.curvatureForm +
      DifferentialForm.exteriorDerivative (chartPrimitive A g q RA i) := by
  change (DifferentialForm.pullbackLinearMap (chartEmbedding C i) (chartEmbedding_contMDiff C i) 2)
      (_ - _) =
    (DifferentialForm.pullbackLinearMap (Prod.snd : chartBase C i × ℂ → ℂ) contMDiff_snd 2)
      (-DifferentialForm.exteriorDerivative ComplexCutoffForm.complementaryForm) +
    (DifferentialForm.exteriorDerivativeLinearMap (IM := IT) (M := chartBase C i × ℂ) 1)
      (_ - _ + _)
  rw [map_sub, map_neg, map_add, map_sub]
  change DifferentialForm.pullback (chartEmbedding C i) (chartEmbedding_contMDiff C i)
      (DifferentialForm.pullback (fun p : C.determinantCore.TotalSpace => p.proj)
        (projection_contMDiff C) (suppliedFirstChernForm g q hm hq A RA)) -
    DifferentialForm.pullback (chartEmbedding C i) (chartEmbedding_contMDiff C i)
      (DifferentialForm.exteriorDerivative (complementaryAngularForm A g q RA)) =
    -DifferentialForm.pullback (Prod.snd : chartBase C i × ℂ → ℂ) contMDiff_snd
      (DifferentialForm.exteriorDerivative ComplexCutoffForm.complementaryForm) +
    (DifferentialForm.exteriorDerivative
      (DifferentialForm.pullback Prod.fst contMDiff_fst (localConnectionForm A g q RA i)) -
    DifferentialForm.exteriorDerivative
      (DifferentialForm.pullback (chartEmbedding C i) (chartEmbedding_contMDiff C i)
        (complementaryAngularForm A g q RA)) +
    DifferentialForm.exteriorDerivative
      (DifferentialForm.pullback Prod.snd contMDiff_snd ComplexCutoffForm.complementaryForm))
  rw [localConnectionForm_chart_exterior A g q RA hm hq]
  rw [DifferentialForm.exteriorDerivative_pullback, DifferentialForm.exteriorDerivative_pullback]
  abel

end IndexTheory.SpinCIndex.DeterminantChartCurvature4
