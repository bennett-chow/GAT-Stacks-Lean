import IndexTheory.Index.ActualPhysicalNativeChart4
import IndexTheory.Index.RealCoefficientL2
import IndexTheory.Index.FullExteriorFrame4
import IndexTheory.Index.HermitianSectionChartL2
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualPhysicalNativeSmooth4
open ActualPhysicalNativeCoefficient4 RealCoefficientL2 HermitianSectionChartL2
open ActualPhysicalNativeChart4 ActualPhysicalNativeL24
open MetricComplexTwoForm4 MetricTwoFormRange4
open DifferentialGeometry Bundle Set Filter
open Spin4 Spin4.WeakLocalization4 Spin4.VariationWeitzenbock4 SmoothDPlus4 FullExteriorFrame4
open scoped Manifold ContDiff Topology
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))


open MeasureTheory HermitianSectionL2 DifferentialGeometry.Integral.Measure
variable [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumePositive : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g
private local instance outputRealNS : NormedSpace ℝ
    (L2Space (F := C6) (V := (complexCore C).Fiber) I (riemannianVolumeMeasure I M g)) :=
  NormedSpace.restrictScalars ℝ ℂ _


local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ R4))
variable (a b : M) (ρ : C^∞⟮I,M;ℝ⟯)
  (hρa : tsupport (ρ : M → ℝ) ⊆ (chartAt H a).source)
  (hρb : tsupport (ρ : M → ℝ) ⊆ (trivializationAt C6 (complexCore C).Fiber b).baseSet)
  {χ : EuStd → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
  (hχa : tsupport χ ⊆ DifferentialGeometry.Analysis.Sobolev.Chart.chartTargetEuclid (I := I) a)
  (hχb : ∀ y ∈ tsupport χ,
    (extChartAt I a).symm (toEuclidean.symm y) ∈ C.baseSet (C.indexAt b))
  (U V : R4)

/-- The completed physical native L2 map agrees almost everywhere with
the genuine smooth real exterior, using its original chart measure and cutoff. -/
theorem physicalNativeL2_smooth_ae [BoundarylessManifold I M]
    (α : SmoothRealOneForm (I := I) (M := M)) :
    physicalNativeL2 C g q hq a b ρ hρa hρb hχ hχc hχa hχb U V
      (smoothEmbedding I (riemannianVolumeMeasure I M g) (fullExterior C g q hm hq α)) =ᵐ[volume]
    (fun y => χ y * ρ ((extChartAt I a).symm (toEuclidean.symm y)) *
      realExterior α ((extChartAt I a).symm (toEuclidean.symm y))
        ![(trivializationAt R4 (TangentSpace I) a).symmL ℝ
            ((extChartAt I a).symm (toEuclidean.symm y)) U,
          (trivializationAt R4 (TangentSpace I) a).symmL ℝ
            ((extChartAt I a).symm (toEuclidean.symm y)) V]) := by
  have he := physicalNativeL2_ae C g q hq a b ρ hρa hρb hχ hχc hχa hχb U V
    (smoothEmbedding I (riemannianVolumeMeasure I M g) (fullExterior C g q hm hq α))
  rw [chartL2_smoothEmbedding] at he
  have hs := (chartCoordinates_memLp I a b ρ.contMDiff hρa hρb
    (fullExterior C g q hm hq α)).coeFn_toLp
  filter_upwards [he,hs] with y hy hy'
  rw [hy]
  change physicalNativeCoefficient g (q (C.indexAt b)) a χ U V y
    ((chartCoordinates_memLp I a b ρ.contMDiff hρa hρb
      (fullExterior C g q hm hq α)).toLp _ y) = _
  rw [hy']
  exact congrFun (actual_physical_native_chart C g q hm hq a b ρ hχa hχb α U V) y
end IndexTheory.Index.ActualPhysicalNativeSmooth4
#print axioms IndexTheory.Index.ActualPhysicalNativeSmooth4.physicalNativeL2_smooth_ae
#lint- only unusedArguments simpNF synTaut
