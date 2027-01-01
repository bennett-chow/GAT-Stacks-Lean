import Continuation.DiracWeakCutoff.ChiralCoefficientExpression
import Continuation.DiracFirstJetImage.PositiveCutoffOutput
import Continuation.DiracFirstJetImage.CutoffSymbolExtension
import Continuation.DiracNegativeFirstJetImage.NegativeCutoffOutput
import Continuation.DiracNegativeFirstJetImage.CutoffSymbolExtensionNegative

/-! Original smooth cutoff equations as exact equalities of L2 classes. -/
noncomputable section
namespace IndexTheory.Index.Spin4.CompletedCutoff4
open Bundle MeasureTheory Set Filter DifferentialGeometry
open ChartCoefficients4 ChartCoefficientExtension4 Smoothability.DiracWeakCutoff
open HermitianSectionL2 HermitianSectionChartL2 FirstJetImage4 CutoffSymbol4
open DifferentialGeometry.Analysis.Sobolev.Chart
open scoped Manifold ContDiff Topology
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x) (R : SpinCFrameRegularity4 A g q)
  (hm : MatchesMetricCoframes (C := C) g q)
  (c d : M) {K : Set EuStd} (hK : IsCompact K)
  (hKΩ : K ⊆ chartCoefficientDomain (C := C) c d)

variable [CompactSpace M] [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (χ η : C^∞⟮I, M; ℝ⟯)
  (hc : tsupport (χ : M → ℝ) ⊆ (chartAt H c).source)
  (hd : tsupport (χ : M → ℝ) ⊆ C.baseSet (C.indexAt d))
  (hηc : tsupport (η : M → ℝ) ⊆ (chartAt H c).source)
  (hηd : tsupport (η : M → ℝ) ⊆ C.baseSet (C.indexAt d))
  (hη : ∀ᶠ x in 𝓝ˢ (tsupport (χ : M → ℝ)), η x = 1)
  (hχK : (fun x => toEuclidean (extChartAt I c x)) '' tsupport (χ : M → ℝ) ⊆ K)

/-- Bounded multiplication by the actual positive cutoff commutator coefficient. -/
def positiveCorrectionLp : Lp positiveSpinors 2 (volume : Measure EuStd) →L[ℝ]
    Lp negativeSpinors 2 (volume : Measure EuStd) :=
  compactCoefficientLp (positiveExtended (C := C) g q χ c d hK hKΩ)
    (positiveExtended_properties A g q R χ c d hK hKΩ).1.continuous
    (positiveExtended_properties A g q R χ c d hK hKΩ).2.1

omit [CompactSpace M] [T2Space M] in
/-- The coefficient multiplier retains the actual cutoff correction almost everywhere. -/
theorem positiveCorrectionLp_apply_ae (U : Lp positiveSpinors 2 (volume : Measure EuStd)) :
    positiveCorrectionLp A g q R c d hK hKΩ χ U =ᵐ[volume]
      fun x => positiveExtended (C := C) g q χ c d hK hKΩ x (U x) :=
  compactCoefficientLp_apply_ae _ _ _ U

include hη hχK in
/-- The genuine smooth cutoff equation in the original L2 classes, including
its actual commutator and the same compact coefficient extension. -/
theorem positiveFirstJetLp_smoothChart (ψ : PositiveSmoothL2 C g) :
    positiveFirstJetLp A g q R c d hK hKΩ
      (smoothChartL2 I g c d χ.contMDiff hc hd ψ)
      (fun j => HermitianSectionH1.derivativeL2Linear I c d χ.contMDiff hc hd
        (EuclideanSpace.single j 1) (toSection I _ ψ)) =
    smoothChartL2 I g c d χ.contMDiff hc hd (WeakDirac4.positiveTestOperator A g q hm R ψ) +
      positiveCorrectionLp A g q R c d hK hKΩ χ
        (smoothChartL2 I g c d η.contMDiff hηc hηd ψ) := by
  let f := chartCoordinatesLinear I c d χ (toSection I _ ψ)
  let p := chartCoordinatesLinear I c d χ
    (toSection I _ (WeakDirac4.positiveTestOperator A g q hm R ψ))
  let u := chartCoordinatesLinear I c d η (toSection I _ ψ)
  have hf : MemLp f 2 volume := chartCoordinates_memLp I c d χ.contMDiff hc hd _
  have hfj (j : Fin (Module.finrank ℝ E4)) :
      MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single j 1)) 2 volume :=
    chartCoordinates_fderiv_memLp I c d χ.contMDiff hc hd _ (EuclideanSpace.single j 1)
  have hp : MemLp p 2 volume := chartCoordinates_memLp I c d χ.contMDiff hc hd _
  have hu : MemLp u 2 volume := chartCoordinates_memLp I c d η.contMDiff hηc hηd _
  have he := (positive_cutoff_extended_coordinates_toSection A g q hm R
    c d χ hc hd hK hKΩ hχK η hη.self_of_nhdsSet ψ).symm.trans
      (positiveCutoff_coordinates_extended A g q hm R c d χ hd hK hKΩ hχK η hη
        (toSection I _ ψ))
  change positiveFirstJetLp A g q R c d hK hKΩ (hf.toLp f)
    (fun j => (hfj j).toLp (fun x => fderiv ℝ f x (EuclideanSpace.single j 1))) =
      hp.toLp p + positiveCorrectionLp A g q R c d hK hKΩ χ (hu.toLp u)
  rw [positiveFirstJetLp_toLp]
  apply Lp.ext
  filter_upwards [(positiveExpression_memLp A g q R c d hK hKΩ hf hfj).coeFn_toLp,
    Lp.coeFn_add (hp.toLp p) (positiveCorrectionLp A g q R c d hK hKΩ χ (hu.toLp u)),
    hp.coeFn_toLp, hu.coeFn_toLp,
    positiveCorrectionLp_apply_ae A g q R c d hK hKΩ χ (hu.toLp u)]
      with x h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂]
  change _ = (hp.toLp p) x + (positiveCorrectionLp A g q R c d hK hKΩ χ (hu.toLp u)) x
  rw [h₃, h₅, h₄]
  exact congrFun he x

/-- Bounded multiplication by the actual negative cutoff commutator coefficient. -/
def negativeCorrectionLp : Lp negativeSpinors 2 (volume : Measure EuStd) →L[ℝ]
    Lp positiveSpinors 2 (volume : Measure EuStd) :=
  compactCoefficientLp (negativeExtended (C := C) g q χ c d hK hKΩ)
    (negativeExtended_properties A g q R χ c d hK hKΩ).1.continuous
    (negativeExtended_properties A g q R χ c d hK hKΩ).2.1

omit [CompactSpace M] [T2Space M] in
/-- The coefficient multiplier retains the actual cutoff correction almost everywhere. -/
theorem negativeCorrectionLp_apply_ae (U : Lp negativeSpinors 2 (volume : Measure EuStd)) :
    negativeCorrectionLp A g q R c d hK hKΩ χ U =ᵐ[volume]
      fun x => negativeExtended (C := C) g q χ c d hK hKΩ x (U x) :=
  compactCoefficientLp_apply_ae _ _ _ U

include hη hχK in
/-- The genuine smooth cutoff equation in the original L2 classes, including
its actual commutator and the same compact coefficient extension. -/
theorem negativeFirstJetLp_smoothChart (ψ : NegativeSmoothL2 C g) :
    negativeFirstJetLp A g q R c d hK hKΩ
      (smoothChartL2 I g c d χ.contMDiff hc hd ψ)
      (fun j => HermitianSectionH1.derivativeL2Linear I c d χ.contMDiff hc hd
        (EuclideanSpace.single j 1) (toSection I _ ψ)) =
    smoothChartL2 I g c d χ.contMDiff hc hd (WeakDirac4.negativeTestOperator A g q hm R ψ) +
      negativeCorrectionLp A g q R c d hK hKΩ χ
        (smoothChartL2 I g c d η.contMDiff hηc hηd ψ) := by
  let f := chartCoordinatesLinear I c d χ (toSection I _ ψ)
  let p := chartCoordinatesLinear I c d χ
    (toSection I _ (WeakDirac4.negativeTestOperator A g q hm R ψ))
  let u := chartCoordinatesLinear I c d η (toSection I _ ψ)
  have hf : MemLp f 2 volume := chartCoordinates_memLp I c d χ.contMDiff hc hd _
  have hfj (j : Fin (Module.finrank ℝ E4)) :
      MemLp (fun x => fderiv ℝ f x (EuclideanSpace.single j 1)) 2 volume :=
    chartCoordinates_fderiv_memLp I c d χ.contMDiff hc hd _ (EuclideanSpace.single j 1)
  have hp : MemLp p 2 volume := chartCoordinates_memLp I c d χ.contMDiff hc hd _
  have hu : MemLp u 2 volume := chartCoordinates_memLp I c d η.contMDiff hηc hηd _
  have he := (negative_cutoff_extended_coordinates_toSection A g q hm R
    c d χ hc hd hK hKΩ hχK η hη.self_of_nhdsSet ψ).symm.trans
      (negativeCutoff_coordinates_extended A g q hm R c d χ hd hK hKΩ hχK η hη
        (toSection I _ ψ))
  change negativeFirstJetLp A g q R c d hK hKΩ (hf.toLp f)
    (fun j => (hfj j).toLp (fun x => fderiv ℝ f x (EuclideanSpace.single j 1))) =
      hp.toLp p + negativeCorrectionLp A g q R c d hK hKΩ χ (hu.toLp u)
  rw [negativeFirstJetLp_toLp]
  apply Lp.ext
  filter_upwards [(negativeExpression_memLp A g q R c d hK hKΩ hf hfj).coeFn_toLp,
    Lp.coeFn_add (hp.toLp p) (negativeCorrectionLp A g q R c d hK hKΩ χ (hu.toLp u)),
    hp.coeFn_toLp, hu.coeFn_toLp,
    negativeCorrectionLp_apply_ae A g q R c d hK hKΩ χ (hu.toLp u)]
      with x h₁ h₂ h₃ h₄ h₅
  rw [h₁, h₂]
  change _ = (hp.toLp p) x + (negativeCorrectionLp A g q R c d hK hKΩ χ (hu.toLp u)) x
  rw [h₃, h₅, h₄]
  exact congrFun he x

end IndexTheory.Index.Spin4.CompletedCutoff4
