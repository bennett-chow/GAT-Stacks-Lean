import Continuation.SpinCCompatibility.Donor.NativeDiracLinearity
import Continuation.SpinCCompatibility.Donor.NativeSmoothRegularity
import Continuation.SpinCCompatibility.Donor.NativeDiracLocalFormula
import Continuation.SpinCCompatibility.Donor.SpinorL2Space4

/-! Selected native SpinC declarations at the preserved Integration pins.
Exact source revisions and adaptations are recorded in Evidence/donor-provenance.json. -/





namespace IndexTheory.Index.Spin4
noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology Matrix
open scoped IndexTheory.Index.ComplexSmoothSections
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

section Manifold
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : DifferentialGeometry.SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)

theorem contMDiff_bundleDiracPlus [I.Boundaryless]
    (hq : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) :
    ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun x => (⟨x, bundleDiracPlus A g q s x⟩ :
        TotalSpace negativeSpinors C.negativeCore.Fiber)) := by
  intro x
  let i := C.indexAt x
  have hx : x ∈ C.baseSet i := C.mem_baseSet_at x
  have hnhds := (C.isOpen_baseSet i).mem_nhds hx
  let : MemTrivializationAtlas (C.positiveRealCore.localTriv i) := ⟨⟨i, rfl⟩⟩
  let : MemTrivializationAtlas (C.negativeRealCore.localTriv i) := ⟨⟨i, rfl⟩⟩
  have hscoord : ContMDiffAt I 𝓘(ℝ, positiveSpinors) ∞
      (coreChartCoordinates C.positiveRealCore i s) x :=
    ((C.positiveRealCore.localTriv i).contMDiffAt_section_iff hx).mp s.contMDiff.contMDiffAt
  apply ((C.negativeRealCore.localTriv i).contMDiffAt_section_iff hx).mpr
  have hlocal : ContMDiffAt I 𝓘(ℝ, negativeSpinors) ∞ (fun y =>
      ∑ a : Fin 4, chiralSymbolPlus (EuclideanSpace.single a 1)
        (mvfderiv I (coreChartCoordinates C.positiveRealCore i s) y
          (((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)) +
        A.positiveForm i y (((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))
          (coreChartCoordinates C.positiveRealCore i s y))) x := by
    apply ContMDiffAt.sum
    intro a _
    have hd := contMDiffAt_mvfderiv_vector_apply hscoord
      ((R.frame_smooth i a).contMDiffAt hnhds)
    have hB := (R.positiveForm_smooth i a).contMDiffAt hnhds
    let L : positiveSpinors →L[ℝ] negativeSpinors :=
      (chiralSymbolPlus (EuclideanSpace.single a 1)).toContinuousLinearMap.restrictScalars ℝ
    have hL : ContDiff ℝ ∞ L := L.contDiff
    exact hL.contMDiff.contMDiffAt.comp x (hd.add (hB.clm_apply hscoord))
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [hnhds] with y hy
  exact bundleDiracPlus_localFormula A g q hq s.mdifferentiableAt i hy

def smoothBundleDiracPlus [I.Boundaryless]
    (hq : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q) :
    ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber →ₗ[ℂ]
      ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber where
  toFun s := ⟨bundleDiracPlus A g q s, contMDiff_bundleDiracPlus A g q hq R s⟩
  map_add' s t := by
    apply ContMDiffSection.ext
    intro x
    exact congrArg (fun u => u x) ((bundleDiracPlusLinear A g q).map_add s t)
  map_smul' z s := by
    apply ContMDiffSection.ext
    intro x
    exact congrArg (fun u => u x) ((bundleDiracPlusLinear A g q).map_smul z s)

theorem smoothBundleDiracPlus_apply [I.Boundaryless]
    (hq : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) (x : M) :
    smoothBundleDiracPlus A g q hq R s x = bundleDiracPlus A g q s x := rfl

theorem contMDiff_bundleDiracMinus [I.Boundaryless]
    (hq : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) :
    ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun x => (⟨x, bundleDiracMinus A g q s x⟩ :
        TotalSpace positiveSpinors C.positiveCore.Fiber)) := by
  intro x
  let i := C.indexAt x
  have hx : x ∈ C.baseSet i := C.mem_baseSet_at x
  have hnhds := (C.isOpen_baseSet i).mem_nhds hx
  let : MemTrivializationAtlas (C.negativeRealCore.localTriv i) := ⟨⟨i, rfl⟩⟩
  let : MemTrivializationAtlas (C.positiveRealCore.localTriv i) := ⟨⟨i, rfl⟩⟩
  have hscoord : ContMDiffAt I 𝓘(ℝ, negativeSpinors) ∞
      (coreChartCoordinates C.negativeRealCore i s) x :=
    ((C.negativeRealCore.localTriv i).contMDiffAt_section_iff hx).mp s.contMDiff.contMDiffAt
  apply ((C.positiveRealCore.localTriv i).contMDiffAt_section_iff hx).mpr
  have hlocal : ContMDiffAt I 𝓘(ℝ, positiveSpinors) ∞ (fun y =>
      ∑ a : Fin 4, chiralSymbolMinus (EuclideanSpace.single a 1)
        (mvfderiv I (coreChartCoordinates C.negativeRealCore i s) y
          (((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1)) +
        A.negativeForm i y (((q i y).toContinuousLinearEquiv g).symm (EuclideanSpace.single a 1))
          (coreChartCoordinates C.negativeRealCore i s y))) x := by
    apply ContMDiffAt.sum
    intro a _
    have hd := contMDiffAt_mvfderiv_vector_apply hscoord
      ((R.frame_smooth i a).contMDiffAt hnhds)
    have hB := (R.negativeForm_smooth i a).contMDiffAt hnhds
    let L : negativeSpinors →L[ℝ] positiveSpinors :=
      (chiralSymbolMinus (EuclideanSpace.single a 1)).toContinuousLinearMap.restrictScalars ℝ
    have hL : ContDiff ℝ ∞ L := L.contDiff
    exact hL.contMDiff.contMDiffAt.comp x (hd.add (hB.clm_apply hscoord))
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [hnhds] with y hy
  exact bundleDiracMinus_localFormula A g q hq s.mdifferentiableAt i hy

def smoothBundleDiracMinus [I.Boundaryless]
    (hq : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q) :
    ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber →ₗ[ℂ]
      ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber where
  toFun s := ⟨bundleDiracMinus A g q s, contMDiff_bundleDiracMinus A g q hq R s⟩
  map_add' s t := by
    apply ContMDiffSection.ext
    intro x
    exact congrArg (fun u => u x) ((bundleDiracMinusLinear A g q).map_add s t)
  map_smul' z s := by
    apply ContMDiffSection.ext
    intro x
    exact congrArg (fun u => u x) ((bundleDiracMinusLinear A g q).map_smul z s)

theorem smoothBundleDiracMinus_apply [I.Boundaryless]
    (hq : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) (x : M) :
    smoothBundleDiracMinus A g q hq R s x = bundleDiracMinus A g q s x := rfl

end Manifold

end
end IndexTheory.Index.Spin4

noncomputable section
namespace IndexTheory.Index.Spin4.WeakDirac4
open Bundle MeasureTheory Filter Set
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open HermitianSectionL2
open scoped Manifold ContDiff Topology

section Tests
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hq : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

def positiveTestOperator : PositiveSmoothL2 C g →ₗ[ℂ] NegativeSmoothL2 C g :=
  smoothBundleDiracPlus A g q hq R

def negativeTestOperator : NegativeSmoothL2 C g →ₗ[ℂ] PositiveSmoothL2 C g :=
  smoothBundleDiracMinus A g q hq R

end Tests
end IndexTheory.Index.Spin4.WeakDirac4
end
