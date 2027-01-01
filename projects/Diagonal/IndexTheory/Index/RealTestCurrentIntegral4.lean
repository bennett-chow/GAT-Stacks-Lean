import IndexTheory.Index.LocalCurrentIntegrand4
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.Spin4.RealTestCurrentIntegral4
open Bundle Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open HermitianSectionL2 HermitianSectionLocalL2 HermitianScalarMultiplier
open VariationCompact4 VariationWeitzenbock4
open scoped Manifold ContDiff Topology
local notation "E4" => EuclideanSpace ℝ (Fin 4)
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  [BoundarylessManifold I M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
open MetricComplexCotangent MetricRealCovectorTest4
variable {ιQ : Type*} (Q : MetricCoframeCover g ιQ)

open HermitianComplexChartPairing HermitianSectionChartL2 HermitianSectionChartAE
open MixedFrameCutoffVariation4 ChartCoefficients4 DifferentialGeometry.Analysis.Sobolev.Chart
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))

open LocalCurrentIntegrand4
/-- Genuine current tested by an arbitrary compact real scalar in the common
base/Q/spin overlap. The auxiliary cutoff is constructed and eliminated; the
remaining current depends only on the supplied frames and original L2 spinors. -/
theorem positive_real_test_integral
    (a b p : M) (r : Fin 4) (φ : R4 → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφt : tsupport φ ⊆ (extChartAt I a).target)
    (hφQ : (extChartAt I a).symm '' tsupport φ ⊆ Q.baseSet (Q.indexAt p))
    (hφb : (extChartAt I a).symm '' tsupport φ ⊆ C.baseSet (C.indexAt b))
    (u : PositiveL2Space C g) (v : NegativeL2Space C g) :
    Integrable (chartDensityPush g a (fun x =>
      ((WeakChartTranspose4.modelTestPullback (I := I) a φ x : ℝ) : ℂ) * inner ℂ
        ((Complex.I / 2 : ℂ) • chiralSymbolPlus (basisCovectorComponents (C := C) g q Q b p r x)
          (localL2 I (riemannianVolumeMeasure I M g) b u x))
        (localL2 I (riemannianVolumeMeasure I M g) b v x))) volume ∧
    inner ℂ (positiveVariationL2 g q hm hq (testForm Q a p r φ hφ hφc hφt hφQ) u) v =
      ∫ y, chartDensityPush g a (fun x =>
        ((WeakChartTranspose4.modelTestPullback (I := I) a φ x : ℝ) : ℂ) * inner ℂ
          ((Complex.I / 2 : ℂ) • chiralSymbolPlus (basisCovectorComponents (C := C) g q Q b p r x)
            (localL2 I (riemannianVolumeMeasure I M g) b u x))
          (localL2 I (riemannianVolumeMeasure I M g) b v x)) y := by
  let K := (extChartAt I a).symm '' tsupport φ
  have hK : IsCompact K := WeakChartTranspose4.isCompact_modelTest_supportImage a hφc hφt
  have hKa : K ⊆ (chartAt H a).source := by
    rintro x ⟨z,hz,rfl⟩
    simpa only [extChartAt_source] using (extChartAt I a).map_target (hφt hz)
  obtain ⟨η,hη,_,hs,he,_⟩ := NestedChartCutoff.exists_smooth_cutoff_of_compact_subset I
    hK (((chartAt H a).open_source.inter (Q.isOpen_baseSet (Q.indexAt p))).inter
      (C.isOpen_baseSet (C.indexAt b)))
    (subset_inter (subset_inter hKa hφQ) hφb)
  have ha : tsupport η ⊆ (chartAt H a).source := fun x hx => (hs hx).1.1
  have hQ : tsupport η ⊆ Q.baseSet (Q.indexAt p) := fun x hx => (hs hx).1.2
  have hb : tsupport η ⊆ C.baseSet (C.indexAt b) := fun x hx => (hs hx).2
  have heK : ∀ x ∈ K, η x = 1 := fun x hx =>
    mem_of_mem_nhds (x := x) (s := {y | η y = 1})
      (he.filter_mono (nhds_le_nhdsSet hx))
  have h := positive_testForm_current_integral g q hm hq Q a b p r φ hφ hφc hφt hφQ
    hη ha hb hQ heK u v
  have heq : (fun x =>
      ((WeakChartTranspose4.modelTestPullback (I := I) a φ x : ℝ) : ℂ) * inner ℂ
        ((Complex.I / 2 : ℂ) • chiralSymbolPlus (basisCovectorComponents (C := C) g q Q b p r x)
          (η x • localL2 I (riemannianVolumeMeasure I M g) b u x))
        (localL2 I (riemannianVolumeMeasure I M g) b v x)) =
      (fun x =>
      ((WeakChartTranspose4.modelTestPullback (I := I) a φ x : ℝ) : ℂ) * inner ℂ
        ((Complex.I / 2 : ℂ) • chiralSymbolPlus (basisCovectorComponents (C := C) g q Q b p r x)
          (localL2 I (riemannianVolumeMeasure I M g) b u x))
        (localL2 I (riemannianVolumeMeasure I M g) b v x)) := by
    funext x
    by_cases hz : WeakChartTranspose4.modelTestPullback (I := I) a φ x = 0
    · simp only [hz,Complex.ofReal_zero,zero_mul]
    · have hxK := WeakChartTranspose4.modelTestPullback_tsupport a hφc hφt
        (subset_tsupport _ hz)
      rw [heK x hxK,one_smul]
  simpa only [heq] using h

/-- Genuine current tested by an arbitrary compact real scalar in the common
base/Q/spin overlap. The auxiliary cutoff is constructed and eliminated; the
remaining current depends only on the supplied frames and original L2 spinors. -/
theorem negative_real_test_integral
    (a b p : M) (r : Fin 4) (φ : R4 → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφt : tsupport φ ⊆ (extChartAt I a).target)
    (hφQ : (extChartAt I a).symm '' tsupport φ ⊆ Q.baseSet (Q.indexAt p))
    (hφb : (extChartAt I a).symm '' tsupport φ ⊆ C.baseSet (C.indexAt b))
    (u : NegativeL2Space C g) (v : PositiveL2Space C g) :
    Integrable (chartDensityPush g a (fun x =>
      ((WeakChartTranspose4.modelTestPullback (I := I) a φ x : ℝ) : ℂ) * inner ℂ
        ((Complex.I / 2 : ℂ) • chiralSymbolMinus (basisCovectorComponents (C := C) g q Q b p r x)
          (localL2 I (riemannianVolumeMeasure I M g) b u x))
        (localL2 I (riemannianVolumeMeasure I M g) b v x))) volume ∧
    inner ℂ (negativeVariationL2 g q hm hq (testForm Q a p r φ hφ hφc hφt hφQ) u) v =
      ∫ y, chartDensityPush g a (fun x =>
        ((WeakChartTranspose4.modelTestPullback (I := I) a φ x : ℝ) : ℂ) * inner ℂ
          ((Complex.I / 2 : ℂ) • chiralSymbolMinus (basisCovectorComponents (C := C) g q Q b p r x)
            (localL2 I (riemannianVolumeMeasure I M g) b u x))
          (localL2 I (riemannianVolumeMeasure I M g) b v x)) y := by
  let K := (extChartAt I a).symm '' tsupport φ
  have hK : IsCompact K := WeakChartTranspose4.isCompact_modelTest_supportImage a hφc hφt
  have hKa : K ⊆ (chartAt H a).source := by
    rintro x ⟨z,hz,rfl⟩
    simpa only [extChartAt_source] using (extChartAt I a).map_target (hφt hz)
  obtain ⟨η,hη,_,hs,he,_⟩ := NestedChartCutoff.exists_smooth_cutoff_of_compact_subset I
    hK (((chartAt H a).open_source.inter (Q.isOpen_baseSet (Q.indexAt p))).inter
      (C.isOpen_baseSet (C.indexAt b)))
    (subset_inter (subset_inter hKa hφQ) hφb)
  have ha : tsupport η ⊆ (chartAt H a).source := fun x hx => (hs hx).1.1
  have hQ : tsupport η ⊆ Q.baseSet (Q.indexAt p) := fun x hx => (hs hx).1.2
  have hb : tsupport η ⊆ C.baseSet (C.indexAt b) := fun x hx => (hs hx).2
  have heK : ∀ x ∈ K, η x = 1 := fun x hx =>
    mem_of_mem_nhds (x := x) (s := {y | η y = 1})
      (he.filter_mono (nhds_le_nhdsSet hx))
  have h := negative_testForm_current_integral g q hm hq Q a b p r φ hφ hφc hφt hφQ
    hη ha hb hQ heK u v
  have heq : (fun x =>
      ((WeakChartTranspose4.modelTestPullback (I := I) a φ x : ℝ) : ℂ) * inner ℂ
        ((Complex.I / 2 : ℂ) • chiralSymbolMinus (basisCovectorComponents (C := C) g q Q b p r x)
          (η x • localL2 I (riemannianVolumeMeasure I M g) b u x))
        (localL2 I (riemannianVolumeMeasure I M g) b v x)) =
      (fun x =>
      ((WeakChartTranspose4.modelTestPullback (I := I) a φ x : ℝ) : ℂ) * inner ℂ
        ((Complex.I / 2 : ℂ) • chiralSymbolMinus (basisCovectorComponents (C := C) g q Q b p r x)
          (localL2 I (riemannianVolumeMeasure I M g) b u x))
        (localL2 I (riemannianVolumeMeasure I M g) b v x)) := by
    funext x
    by_cases hz : WeakChartTranspose4.modelTestPullback (I := I) a φ x = 0
    · simp only [hz,Complex.ofReal_zero,zero_mul]
    · have hxK := WeakChartTranspose4.modelTestPullback_tsupport a hφc hφt
        (subset_tsupport _ hz)
      rw [heK x hxK,one_smul]
  simpa only [heq] using h

end IndexTheory.Index.Spin4.RealTestCurrentIntegral4
