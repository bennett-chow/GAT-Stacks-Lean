import IndexTheory.Index.ActualPhysicalNativeCoefficient4
import IndexTheory.Index.RealCoefficientL2
import IndexTheory.Index.FullExteriorFrame4
import IndexTheory.Index.HermitianSectionChartL2
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.ActualPhysicalNativeL24
open ActualPhysicalNativeCoefficient4 RealCoefficientL2 HermitianSectionChartL2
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

/-- Bounded native two-form evaluation on the ORIGINAL physical Hermitian L2
completion, using its actual chart map and the proved physical coefficient.
The Riemannian-to-Euclidean density comparison remains in that chart map. -/
def physicalNativeL2 :
    L2Space (F := C6) (V := (complexCore C).Fiber) I (riemannianVolumeMeasure I M g) →L[ℝ]
      Lp ℝ 2 (volume : Measure EuStd) :=
  (compactMultiplier volume (physicalNativeCoefficient g (q (C.indexAt b)) a χ U V)
    (physicalNativeCoefficient_contDiff g (q (C.indexAt b)) (C.baseSet (C.indexAt b))
      (C.isOpen_baseSet _) (hq _) a hχ hχa hχb U V).continuous
    (physicalNativeCoefficient_hasCompactSupport g (q (C.indexAt b)) a hχc U V)).comp
    ((chartL2 (F := C6) (V := (complexCore C).Fiber) I g a b ρ.contMDiff hρa hρb).restrictScalars ℝ)

/-- The exact AE native representative of an actual physical completed L2 value. -/
theorem physicalNativeL2_ae
    (u : L2Space (F := C6) (V := (complexCore C).Fiber) I (riemannianVolumeMeasure I M g)) :
    physicalNativeL2 C g q hq a b ρ hρa hρb hχ hχc hχa hχb U V u =ᵐ[volume]
      (fun y => physicalNativeCoefficient g (q (C.indexAt b)) a χ U V y
        (chartL2 (F := C6) (V := (complexCore C).Fiber) I g a b ρ.contMDiff hρa hρb u y)) :=
  compactMultiplier_ae volume (physicalNativeCoefficient g (q (C.indexAt b)) a χ U V)
    (physicalNativeCoefficient_contDiff g (q (C.indexAt b)) (C.baseSet (C.indexAt b))
      (C.isOpen_baseSet _) (hq _) a hχ hχa hχb U V).continuous
    (physicalNativeCoefficient_hasCompactSupport g (q (C.indexAt b)) a hχc U V)
    (chartL2 (F := C6) (V := (complexCore C).Fiber) I g a b ρ.contMDiff hρa hρb u)

/-- The same physical native operator preserves every actual L2 limit. -/
theorem tendsto_physicalNativeL2
    {u : ℕ → L2Space (F := C6) (V := (complexCore C).Fiber) I (riemannianVolumeMeasure I M g)}
    {v : L2Space (F := C6) (V := (complexCore C).Fiber) I (riemannianVolumeMeasure I M g)}
    (hu : Tendsto u atTop (𝓝 v)) :
    Tendsto (fun n => physicalNativeL2 C g q hq a b ρ hρa hρb hχ hχc hχa hχb U V (u n))
      atTop (𝓝 (physicalNativeL2 C g q hq a b ρ hρa hρb hχ hχc hχa hχb U V v)) :=
  ((physicalNativeL2 C g q hq a b ρ hρa hρb hχ hχc hχa hχb U V).continuous.tendsto v).comp hu
end IndexTheory.Index.ActualPhysicalNativeL24
#print axioms IndexTheory.Index.ActualPhysicalNativeL24.physicalNativeL2_ae
#lint- only unusedArguments simpNF synTaut
