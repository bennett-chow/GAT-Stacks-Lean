import IndexTheory.SpinCIndex.Applications.DeterminantChartCurvature4
import IndexTheory.SpinCIndex.Applications.ComplexCutoffRelativeClass
import IndexTheory.SpinCIndex.Applications.RelativeIntegrationExactComparison
import IndexTheory.SpinCIndex.Applications.RelativeIntegrationPullback
import IndexTheory.SpinCIndex.Applications.DeterminantRelativeClass4

/-! The actual curvature relative class restricts on EVERY full original bundle chart to the fixed complex flat relative class. The proof integrates the constructed exterior-vanishing connection primitive in the existing relative smooth cohomology. These cohomology adapters use the existing Type-0 API; analytic form identities remain universe-general. No positive integral Thom image or global uniqueness is asserted. -/

noncomputable section
open Bundle Set Filter Topology DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.DeterminantChartRelative4
open IndexTheory.Index IndexTheory.Index.Spin4 IndexTheory.DeRham
open DeterminantLocalChart4 DeterminantChartConnection4 DeterminantChartExpression4
open DeterminantChartCurvature4 DeterminantCurvatureExtension4
open DeterminantRelativeClass4 RelativeSmoothIntegration RelativeIntegrationPullback
open RelativeIntegrationExactComparison
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
local notation "IT" => I.prod 𝓘(ℝ, ℂ)

/-- The full chart exterior, retaining every point of the original base chart. -/
def chartExterior (i : ι) : Set (chartBase C i × ℂ) := {p | 2 < ‖p.2‖}

omit [IsManifold I ∞ M] in
theorem chartEmbedding_mapsTo_exterior (i : ι) :
    MapsTo (chartEmbedding C i) (chartExterior (C := C) i) (exterior (C := C)) := by
  intro p hp
  apply (mem_exterior_iff (chartEmbedding C i p)).mpr
  rw [chartEmbedding_norm]
  exact hp

omit [IsManifold I ∞ M] in
theorem snd_mapsTo_exterior (i : ι) :
    MapsTo (Prod.snd : chartBase C i × ℂ → ℂ) (chartExterior (C := C) i)
      ComplexCutoffRelativeClass.exterior := fun _ hp => hp

variable (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (RA : SpinCFrameRegularity4 A g q)
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : EuclideanSpace ℝ (Fin 4), ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))

/-- The ACTUAL relative curvature class restricts to the fixed flat class on the WHOLE chart. -/
theorem curvatureRelativeClass_chart (i : ι) :
    relCohomologyMap (chartEmbedding C i) (chartEmbedding_contMDiff C i)
      (chartEmbedding_mapsTo_exterior (C := C) i) 2
      (curvatureRelativeClass A g q RA hm hq) =
    relCohomologyMap (Prod.snd : chartBase C i × ℂ → ℂ) contMDiff_snd
      (snd_mapsTo_exterior (C := C) i) 2 ComplexCutoffRelativeClass.curvatureRelativeClass := by
  let α := DifferentialForm.pullback (chartEmbedding C i) (chartEmbedding_contMDiff C i)
    (cutoffCurvatureForm A g q RA hm hq)
  let β : DifferentialForm IT (chartBase C i × ℂ) 2 :=
    DifferentialForm.pullback Prod.snd contMDiff_snd ComplexCutoffForm.curvatureForm
  have hαA : ∀ p ∈ chartExterior (C := C) i, α p = 0 := by
    intro p hp
    ext v
    change cutoffCurvatureForm A g q RA hm hq (chartEmbedding C i p) _ = 0
    rw [cutoffCurvatureForm_vanishes_exterior A g q RA hm hq _
      (chartEmbedding_mapsTo_exterior i hp)]
    rfl
  have hβA : ∀ p ∈ chartExterior (C := C) i, β p = 0 := by
    intro p hp
    ext v
    change ComplexCutoffForm.curvatureForm p.2 _ = 0
    rw [ComplexCutoffRelativeClass.curvatureForm_vanishes_exterior p.2 hp]
    rfl
  have hα : DifferentialForm.exteriorDerivative α = 0 := by
    rw [← DifferentialForm.exteriorDerivative_pullback,
      cutoffCurvatureForm_isClosed A g q RA hm hq]
    exact (DifferentialForm.pullbackLinearMap (chartEmbedding C i)
      (chartEmbedding_contMDiff C i) 3).map_zero
  have hβ : DifferentialForm.exteriorDerivative β = 0 := by
    rw [← DifferentialForm.exteriorDerivative_pullback,
      ComplexCutoffRelativeClass.curvatureForm_isClosed]
    exact (DifferentialForm.pullbackLinearMap
      (Prod.snd : chartBase C i × ℂ → ℂ) contMDiff_snd 3).map_zero
  have h1 := integrationClass_pullback (chartExterior (C := C) i)
    (exterior (C := C) : Set C.determinantCore.TotalSpace)
    (chartEmbedding C i) (chartEmbedding_contMDiff C i)
    (chartEmbedding_mapsTo_exterior (C := C) i) 2
    (cutoffCurvatureForm A g q RA hm hq)
    (cutoffCurvatureForm_vanishes_exterior A g q RA hm hq)
    (cutoffCurvatureForm_isClosed A g q RA hm hq) hαA hα
  have h2 := integrationClass_pullback (chartExterior (C := C) i)
    (ComplexCutoffRelativeClass.exterior : Set ℂ)
    (Prod.snd : chartBase C i × ℂ → ℂ) contMDiff_snd
    (snd_mapsTo_exterior (C := C) i) 2 ComplexCutoffForm.curvatureForm
    ComplexCutoffRelativeClass.curvatureForm_vanishes_exterior
    ComplexCutoffRelativeClass.curvatureForm_isClosed hβA hβ
  apply h1.symm.trans
  apply Eq.trans _ h2
  apply integrationClass_eq_of_sub_eq_exterior _ 1 _ _ _ _ _ _
    (chartPrimitive A g q RA i)
    (fun p hp => chartPrimitive_vanishes A g q RA i p hp)
  exact sub_eq_iff_eq_add.mpr ((cutoffCurvatureForm_chart A g q RA hm hq i).trans (add_comm _ _))

end IndexTheory.SpinCIndex.DeterminantChartRelative4
