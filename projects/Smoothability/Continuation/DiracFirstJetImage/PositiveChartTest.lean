import Continuation.DiracFirstJetImage.ModelPullbackDerivative
import Continuation.DiracSecondCoordinate.Donor.SmoothCoordinates
import Continuation.SpinCCompatibility.Donor.NativeSmoothTestOperators

/-! Exact original positive chart-test constructor and native local Dirac laws.
Fixed donor 1e3d52b, SpinorWeakChartTranspose4:549–639. Selected for receiving verification. -/
noncomputable section
namespace IndexTheory.Index.Spin4.WeakChartTranspose4
open Bundle Filter Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open HermitianSectionL2 HermitianSectionLocalL2 HermitianSectionChartL2
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology

open MeasureTheory DifferentialGeometry.Integral.Measure WeakDirac4
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x, MetricTangentCoframe g x)
  (hmatch : MatchesMetricCoframes (C := C) g q) (R : SpinCFrameRegularity4 A g q)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- This is the original positive smooth bundle test, with a genuinely
compact Euclidean input and only chart-support hypotheses. -/
def positiveChartTest (a b : M) (ψ : E4 → positiveSpinors)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b)) :
    PositiveSmoothL2 C g := bundleTest a b ψ hψ hψc hψt hψb

omit [I.Boundaryless] in
theorem positiveChartTest_coordinates (a b : M) (ψ : E4 → positiveSpinors)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b)) (x : M) :
    coordinates I (riemannianVolumeMeasure I M g) b
      (positiveChartTest g a b ψ hψ hψc hψt hψb) x = modelTestPullback (I := I) a ψ x := by
  by_cases hx : x ∈ C.baseSet (C.indexAt b)
  · rw [coordinates,
      (trivializationAt positiveSpinors C.positiveCore.Fiber b).coe_linearMapAt_of_mem
      (R := ℂ) hx]
    exact bundleTest_coordinates a b ψ hψ hψc hψt hψb hx
  · have hz : modelTestPullback (I := I) a ψ x = 0 :=
      image_eq_zero_of_notMem_tsupport
        (fun hs => hx (hψb (modelTestPullback_tsupport a hψc hψt hs)))
    change (trivializationAt positiveSpinors C.positiveCore.Fiber b).linearMapAt ℂ x
      ((trivializationAt positiveSpinors C.positiveCore.Fiber b).symmL ℝ x
        (modelTestPullback (I := I) a ψ x)) = _
    rw [hz, map_zero, map_zero]

/-- On the overlap, the test operator is the genuine first-order coordinate
Dirac expression: the derivative of the Euclidean test plus actual A. -/
theorem positiveChartTest_dirac_local (a b : M) (ψ : E4 → positiveSpinors)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b))
    {x : M} (hxa : x ∈ (extChartAt I a).source) (hxb : x ∈ C.baseSet (C.indexAt b)) :
    coordinates I (riemannianVolumeMeasure I M g) b
      (positiveTestOperator A g q hmatch R (positiveChartTest g a b ψ hψ hψc hψt hψb)) x =
      ∑ r : Fin 4, chiralSymbolPlus (EuclideanSpace.single r 1)
        (fderiv ℝ ψ (extChartAt I a x)
          (mfderiv I 𝓘(ℝ,E4) (extChartAt I a) x
            (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))) +
          A.positiveForm (C.indexAt b) x
            (((q (C.indexAt b) x).toContinuousLinearEquiv g).symm (EuclideanSpace.single r 1))
            (ψ (extChartAt I a x))) := by
  let t := toSection I (riemannianVolumeMeasure I M g) (positiveChartTest g a b ψ hψ hψc hψt hψb)
  have he : coreChartCoordinates C.positiveRealCore (C.indexAt b) t =ᶠ[𝓝 x]
      modelTestPullback (I := I) a ψ := by
    filter_upwards [(C.isOpen_baseSet (C.indexAt b)).mem_nhds hxb] with y hy
    exact bundleTest_coordinates (V := C.positiveCore.Fiber) a b ψ hψ hψc hψt hψb hy
  have hd : mvfderiv I (coreChartCoordinates C.positiveRealCore (C.indexAt b) t) x =
      mvfderiv I (modelTestPullback (I := I) a ψ) x := by
    unfold mvfderiv
    rw [he.mfderiv_eq,he.self_of_nhds]
    rfl
  rw [coordinates, (trivializationAt negativeSpinors C.negativeCore.Fiber b).coe_linearMapAt_of_mem
    (R := ℂ) hxb]
  change (C.negativeCore.localTriv (C.indexAt b) ⟨x,bundleDiracPlus A g q t x⟩).2 = _
  rw [bundleDiracPlus_localFormula A g q hmatch t.mdifferentiableAt (C.indexAt b) hxb,
    hd, he.self_of_nhds, modelTestPullback_apply a ψ hxa]
  apply Finset.sum_congr rfl
  intro r _
  rw [mvfderiv_modelTestPullback a hψ hxa]

theorem positiveChartTest_dirac_on_target (a b : M) (ψ : E4 → positiveSpinors)
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψt : tsupport ψ ⊆ (extChartAt I a).target)
    (hψb : (extChartAt I a).symm '' tsupport ψ ⊆ C.baseSet (C.indexAt b))
    {y : E4} (hy : y ∈ (extChartAt I a).target) :
    coordinates I (riemannianVolumeMeasure I M g) b
      (positiveTestOperator A g q hmatch R (positiveChartTest g a b ψ hψ hψc hψt hψb))
      ((extChartAt I a).symm y) =
      ∑ r : Fin 4, chiralSymbolPlus (EuclideanSpace.single r 1)
        (fderiv ℝ ψ y
          (mfderiv I 𝓘(ℝ,E4) (extChartAt I a) ((extChartAt I a).symm y)
            (((q (C.indexAt b) ((extChartAt I a).symm y)).toContinuousLinearEquiv g).symm
              (EuclideanSpace.single r 1))) +
          A.positiveForm (C.indexAt b) ((extChartAt I a).symm y)
            (((q (C.indexAt b) ((extChartAt I a).symm y)).toContinuousLinearEquiv g).symm
              (EuclideanSpace.single r 1)) (ψ y)) := by
  by_cases hb : (extChartAt I a).symm y ∈ C.baseSet (C.indexAt b)
  · simpa only [(extChartAt I a).right_inv hy] using
      positiveChartTest_dirac_local A g q hmatch R a b ψ hψ hψc hψt hψb
        ((extChartAt I a).map_target hy) hb
  · have hn : y ∉ tsupport ψ := fun hs => hb (hψb ⟨y,hs,rfl⟩)
    rw [coordinates,
      (trivializationAt negativeSpinors C.negativeCore.Fiber b).linearMapAt_def_of_notMem
        (R := ℂ) hb, LinearMap.zero_apply, fderiv_of_notMem_tsupport ℝ hn,
      image_eq_zero_of_notMem_tsupport hn]
    simp only [map_zero, add_zero]
    symm
    apply Finset.sum_eq_zero
    intro r _
    change chiralSymbolPlus (EuclideanSpace.single r 1) 0 = 0
    exact map_zero _


end IndexTheory.Index.Spin4.WeakChartTranspose4
