import IndexTheory.Index.SpinorZeroOrderH1Bound4
import IndexTheory.Index.HermitianSectionChartAE
import IndexTheory.Index.LpPointwiseClosure
import Mathlib.Tactic.Linter

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.Spin4.CutoffSymbolChart4
open Bundle Filter Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionChartL2 HermitianSectionChartAE
open WeakLocalization4 VariationCompact4 VariationWeitzenbock4 ZeroOrderH1Four ChartCoefficients4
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
  [T2Space M] [CompactSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ,ℝ) ∞ χ)
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual real commutator matrix. The inverse determinant factor cancels i/2. -/
def positiveCutoffMatrix (a b : M) (y : EuStd) : positiveSpinors →L[ℝ] negativeSpinors :=
  (-2 * Complex.I : ℂ) • positiveVariationMatrix (C := C) g q (cutoffDifferential hχ) a b y

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- No Fourier factor appears in the real cutoff commutator. -/
theorem positiveCutoffMatrix_eq (a b : M) (y : EuStd) :
    positiveCutoffMatrix (C := C) g q hχ a b y =
      ∑ r : Fin 4,
        (mvfderiv I χ (chartInverse (I := I) a y)
          (((q (C.indexAt b) (chartInverse (I := I) a y)).toContinuousLinearEquiv g).symm
            (EuclideanSpace.single r 1))) •
          (chiralSymbolPlus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ := by
  unfold positiveCutoffMatrix positiveVariationMatrix
  rw [smul_smul]
  have hc : (-2 * Complex.I : ℂ) * (Complex.I / 2) = 1 := by
    calc
      _ = -(Complex.I * Complex.I) := by ring
      _ = 1 := by rw [Complex.I_mul_I]; norm_num
  rw [hc, one_smul]
  rfl

omit [T2Space M] [CompactSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
include hq in
theorem contDiffOn_positiveCutoffMatrix (a b : M) :
    ContDiffOn ℝ ∞ (positiveCutoffMatrix (C := C) g q hχ a b)
      (chartCoefficientDomain (C := C) a b) :=
  (contDiffOn_positiveVariationMatrix g q hq (cutoffDifferential hχ) a b).const_smul _

/-- Whole-function smooth chart action of the actual original cutoff symbol. -/
theorem positiveCutoffMatrix_chartCoordinates (a b : M) (η : M → ℝ)
    (hηb : tsupport η ⊆ C.baseSet (C.indexAt b)) (s : PositiveSmoothL2 C g) :
    chartCoordinatesLinear I a b η (toSection I _ (positiveCutoffSymbolSmooth g q hm hq hχ s)) =
      fun y => positiveCutoffMatrix (C := C) g q hχ a b y
        (chartCoordinatesLinear I a b η (toSection I _ s) y) := by
  change chartCoordinatesLinear I a b η
    ((-2 * Complex.I : ℂ) • toSection I _ (positiveVariationSmooth g q hm hq (cutoffDifferential hχ) s)) = _
  rw [map_smul, positiveVariationMatrix_chartCoordinates g q hm hq (cutoffDifferential hχ) a b η hηb s]
  rfl

/-- Genuine L2 cutoff action, identified from the SAME original smooth density.
No proposed product membership or representative identity is assumed. -/
theorem positiveCutoffSymbolL2_chart_ae (a b : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ C.baseSet (C.indexAt b)) (u : PositiveL2Space C g) :
    (chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g a b hη hηa hηb
      (positiveCutoffSymbolL2 g q hm hq hχ u) : EuStd → negativeSpinors) =ᵐ[volume]
    fun y => positiveCutoffMatrix (C := C) g q hχ a b y
      (chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g a b hη hηa hηb u y) := by
  let P := chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g a b hη hηa hηb
  let U := chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g a b hη hηa hηb
  let R := U.comp (positiveCutoffSymbolL2 g q hm hq hχ)
  apply LpPointwiseClosure.ae_eq_of_dense
    (positiveSmoothEmbedding C g) (denseRange_positiveSmoothEmbedding C g)
    P R P.continuous R.continuous
    (fun y v => positiveCutoffMatrix (C := C) g q hχ a b y v)
    (fun y => (positiveCutoffMatrix (C := C) g q hχ a b y).continuous) ?_ u
  intro s
  have hin : (P (positiveSmoothEmbedding C g s) : EuStd → positiveSpinors) =ᵐ[volume]
      chartCoordinatesLinear I a b η (toSection I _ s) := by
    have he := chartL2_smoothEmbedding (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g a b hη hηa hηb s
    exact Filter.EventuallyEq.trans (Filter.Eventually.of_forall (fun y => congrArg
      (fun v : Lp positiveSpinors 2 (volume : Measure EuStd) => v y) he))
      (chartCoordinates_memLp I a b hη hηa hηb (toSection I _ s)).coeFn_toLp
  have heV := positiveCutoffSymbolL2_smooth g q hm hq hχ s
  have he : R (positiveSmoothEmbedding C g s) =
      smoothChartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g a b hη hηa hηb (positiveCutoffSymbolSmooth g q hm hq hχ s) :=
    (congrArg U heV).trans (chartL2_smoothEmbedding
      (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g a b hη hηa hηb (positiveCutoffSymbolSmooth g q hm hq hχ s))
  have hout : (R (positiveSmoothEmbedding C g s) : EuStd → negativeSpinors) =ᵐ[volume]
      chartCoordinatesLinear I a b η (toSection I _ (positiveCutoffSymbolSmooth g q hm hq hχ s)) :=
    Filter.EventuallyEq.trans (Filter.Eventually.of_forall (fun y => congrArg
      (fun v : Lp negativeSpinors 2 (volume : Measure EuStd) => v y) he))
      (chartCoordinates_memLp I a b hη hηa hηb
        (toSection I _ (positiveCutoffSymbolSmooth g q hm hq hχ s))).coeFn_toLp
  filter_upwards [hin,hout] with y hyin hyout
  rw [hyout,hyin]
  exact congrFun (positiveCutoffMatrix_chartCoordinates g q hm hq hχ a b η hηb s) y

/-- Actual real commutator matrix. The inverse determinant factor cancels i/2. -/
def negativeCutoffMatrix (a b : M) (y : EuStd) : negativeSpinors →L[ℝ] positiveSpinors :=
  (-2 * Complex.I : ℂ) • negativeVariationMatrix (C := C) g q (cutoffDifferential hχ) a b y

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
/-- No Fourier factor appears in the real cutoff commutator. -/
theorem negativeCutoffMatrix_eq (a b : M) (y : EuStd) :
    negativeCutoffMatrix (C := C) g q hχ a b y =
      ∑ r : Fin 4,
        (mvfderiv I χ (chartInverse (I := I) a y)
          (((q (C.indexAt b) (chartInverse (I := I) a y)).toContinuousLinearEquiv g).symm
            (EuclideanSpace.single r 1))) •
          (chiralSymbolMinus (EuclideanSpace.single r 1)).toContinuousLinearMap.restrictScalars ℝ := by
  unfold negativeCutoffMatrix negativeVariationMatrix
  rw [smul_smul]
  have hc : (-2 * Complex.I : ℂ) * (Complex.I / 2) = 1 := by
    calc
      _ = -(Complex.I * Complex.I) := by ring
      _ = 1 := by rw [Complex.I_mul_I]; norm_num
  rw [hc, one_smul]
  rfl

omit [T2Space M] [CompactSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
include hq in
theorem contDiffOn_negativeCutoffMatrix (a b : M) :
    ContDiffOn ℝ ∞ (negativeCutoffMatrix (C := C) g q hχ a b)
      (chartCoefficientDomain (C := C) a b) :=
  (contDiffOn_negativeVariationMatrix g q hq (cutoffDifferential hχ) a b).const_smul _

/-- Whole-function smooth chart action of the actual original cutoff symbol. -/
theorem negativeCutoffMatrix_chartCoordinates (a b : M) (η : M → ℝ)
    (hηb : tsupport η ⊆ C.baseSet (C.indexAt b)) (s : NegativeSmoothL2 C g) :
    chartCoordinatesLinear I a b η (toSection I _ (negativeCutoffSymbolSmooth g q hm hq hχ s)) =
      fun y => negativeCutoffMatrix (C := C) g q hχ a b y
        (chartCoordinatesLinear I a b η (toSection I _ s) y) := by
  change chartCoordinatesLinear I a b η
    ((-2 * Complex.I : ℂ) • toSection I _ (negativeVariationSmooth g q hm hq (cutoffDifferential hχ) s)) = _
  rw [map_smul, negativeVariationMatrix_chartCoordinates g q hm hq (cutoffDifferential hχ) a b η hηb s]
  rfl

/-- Genuine L2 cutoff action, identified from the SAME original smooth density.
No proposed product membership or representative identity is assumed. -/
theorem negativeCutoffSymbolL2_chart_ae (a b : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ C.baseSet (C.indexAt b)) (u : NegativeL2Space C g) :
    (chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g a b hη hηa hηb
      (negativeCutoffSymbolL2 g q hm hq hχ u) : EuStd → positiveSpinors) =ᵐ[volume]
    fun y => negativeCutoffMatrix (C := C) g q hχ a b y
      (chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g a b hη hηa hηb u y) := by
  let P := chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber) I g a b hη hηa hηb
  let U := chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber) I g a b hη hηa hηb
  let R := U.comp (negativeCutoffSymbolL2 g q hm hq hχ)
  apply LpPointwiseClosure.ae_eq_of_dense
    (negativeSmoothEmbedding C g) (denseRange_negativeSmoothEmbedding C g)
    P R P.continuous R.continuous
    (fun y v => negativeCutoffMatrix (C := C) g q hχ a b y v)
    (fun y => (negativeCutoffMatrix (C := C) g q hχ a b y).continuous) ?_ u
  intro s
  have hin : (P (negativeSmoothEmbedding C g s) : EuStd → negativeSpinors) =ᵐ[volume]
      chartCoordinatesLinear I a b η (toSection I _ s) := by
    have he := chartL2_smoothEmbedding (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g a b hη hηa hηb s
    exact Filter.EventuallyEq.trans (Filter.Eventually.of_forall (fun y => congrArg
      (fun v : Lp negativeSpinors 2 (volume : Measure EuStd) => v y) he))
      (chartCoordinates_memLp I a b hη hηa hηb (toSection I _ s)).coeFn_toLp
  have heV := negativeCutoffSymbolL2_smooth g q hm hq hχ s
  have he : R (negativeSmoothEmbedding C g s) =
      smoothChartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g a b hη hηa hηb (negativeCutoffSymbolSmooth g q hm hq hχ s) :=
    (congrArg U heV).trans (chartL2_smoothEmbedding
      (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g a b hη hηa hηb (negativeCutoffSymbolSmooth g q hm hq hχ s))
  have hout : (R (negativeSmoothEmbedding C g s) : EuStd → positiveSpinors) =ᵐ[volume]
      chartCoordinatesLinear I a b η (toSection I _ (negativeCutoffSymbolSmooth g q hm hq hχ s)) :=
    Filter.EventuallyEq.trans (Filter.Eventually.of_forall (fun y => congrArg
      (fun v : Lp positiveSpinors 2 (volume : Measure EuStd) => v y) he))
      (chartCoordinates_memLp I a b hη hηa hηb
        (toSection I _ (negativeCutoffSymbolSmooth g q hm hq hχ s))).coeFn_toLp
  filter_upwards [hin,hout] with y hyin hyout
  rw [hyout,hyin]
  exact congrFun (negativeCutoffMatrix_chartCoordinates g q hm hq hχ a b η hηb s) y

/-- The genuine chart/spin overlap where the actual cutoff is nonzero. -/
def nonzeroCutoffDomain (a b : M) : Set EuStd :=
  chartCoefficientDomain (C := C) a b ∩ {y | χ (chartInverse (I := I) a y) ≠ 0}

omit [T2Space M] [CompactSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
include hχ in
theorem isOpen_nonzeroCutoffDomain (a b : M) :
    IsOpen (nonzeroCutoffDomain (C := C) (χ := χ) a b) := by
  have hc : ContinuousOn (fun y => χ (chartInverse (I := I) a y))
      (chartCoefficientDomain (C := C) a b) := by
    intro y hy
    exact (contDiffAt_chartInverse_comp (C := C) a b hχ.contMDiffOn hy).continuousAt.continuousWithinAt
  exact hc.isOpen_inter_preimage (isOpen_chartCoefficientDomain (C := C) a b)
    isClosed_singleton.isOpen_compl

/-- The SAME continuous cutoff and correction witnesses obey the actual
real symbol identity wherever the original cutoff is nonzero. -/
theorem positive_same_witness_correction (a b : M)
    (hχa : tsupport χ ⊆ (chartAt H a).source)
    (hχb : tsupport χ ⊆ C.baseSet (C.indexAt b))
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (hηone : ∀ x ∈ tsupport χ, η x = 1)
    (u : PositiveL2Space C g) (f : EuStd → positiveSpinors) (s : EuStd → negativeSpinors)
    (hf : Continuous f) (hs : Continuous s)
    (hfAE : f =ᵐ[volume] (chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g a b hχ hχa hχb u : EuStd → positiveSpinors))
    (hsAE : s =ᵐ[volume] (chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g a b hη hηa hηb (positiveCutoffSymbolL2 g q hm hq hχ u) : EuStd → negativeSpinors)) :
    EqOn s (fun y => positiveCutoffMatrix (C := C) g q hχ a b y
      ((χ (chartInverse (I := I) a y))⁻¹ • f y))
      (nonzeroCutoffDomain (C := C) (χ := χ) a b) := by
  have hΩ := isOpen_nonzeroCutoffDomain (C := C) hχ a b
  have hc : ContinuousOn (fun y => χ (chartInverse (I := I) a y))
      (nonzeroCutoffDomain (C := C) (χ := χ) a b) := by
    intro y hy
    exact (contDiffAt_chartInverse_comp (C := C) a b hχ.contMDiffOn hy.1).continuousAt.continuousWithinAt
  have hc' := hc.inv₀ (fun y hy => hy.2)
  have hM := ((contDiffOn_positiveCutoffMatrix g q hq hχ a b).continuousOn.mono
    (fun _ hy => hy.1)).clm_apply (hc'.smul hf.continuousOn)
  apply Measure.eqOn_open_of_ae_eq (μ := (volume : Measure EuStd)) _ hΩ hs.continuousOn hM
  apply (ae_restrict_iff' hΩ.measurableSet).mpr
  filter_upwards [hfAE, hsAE,
    positiveCutoffSymbolL2_chart_ae g q hm hq hχ a b hη hηa hηb u,
    chartL2_ae (F := positiveSpinors) (V := C.positiveCore.Fiber) I g a b hχ hχa hχb u,
    chartL2_ae (F := positiveSpinors) (V := C.positiveCore.Fiber) I g a b hη hηa hηb u]
    with y hfy hsy hSy hχy hηy
  intro hy
  have hyt : y ∈ chartTargetEuclid (I := I) a := by
    rcases hy.1 with ⟨z,hz,rfl⟩
    exact ⟨z,hz.1,rfl⟩
  have hone := hηone (chartInverse (I := I) a y) (subset_tsupport χ hy.2)
  rw [pushed_apply_of_mem I a _ hyt] at hχy hηy
  change _ = χ (chartInverse (I := I) a y) • _ at hχy
  change _ = η (chartInverse (I := I) a y) • _ at hηy
  rw [hone, one_smul] at hηy
  have hin : chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g a b hη hηa hηb u y = (χ (chartInverse (I := I) a y))⁻¹ • f y := by
    rw [hηy,hfy,hχy,smul_smul,inv_mul_cancel₀ hy.2,one_smul]
  exact hsy.trans (hSy.trans (congrArg (positiveCutoffMatrix (C := C) g q hχ a b y) hin))

/-- The SAME continuous cutoff and correction witnesses obey the actual
real symbol identity wherever the original cutoff is nonzero. -/
theorem negative_same_witness_correction (a b : M)
    (hχa : tsupport χ ⊆ (chartAt H a).source)
    (hχb : tsupport χ ⊆ C.baseSet (C.indexAt b))
    {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (hηone : ∀ x ∈ tsupport χ, η x = 1)
    (u : NegativeL2Space C g) (f : EuStd → negativeSpinors) (s : EuStd → positiveSpinors)
    (hf : Continuous f) (hs : Continuous s)
    (hfAE : f =ᵐ[volume] (chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g a b hχ hχa hχb u : EuStd → negativeSpinors))
    (hsAE : s =ᵐ[volume] (chartL2 (F := positiveSpinors) (V := C.positiveCore.Fiber)
      I g a b hη hηa hηb (negativeCutoffSymbolL2 g q hm hq hχ u) : EuStd → positiveSpinors)) :
    EqOn s (fun y => negativeCutoffMatrix (C := C) g q hχ a b y
      ((χ (chartInverse (I := I) a y))⁻¹ • f y))
      (nonzeroCutoffDomain (C := C) (χ := χ) a b) := by
  have hΩ := isOpen_nonzeroCutoffDomain (C := C) hχ a b
  have hc : ContinuousOn (fun y => χ (chartInverse (I := I) a y))
      (nonzeroCutoffDomain (C := C) (χ := χ) a b) := by
    intro y hy
    exact (contDiffAt_chartInverse_comp (C := C) a b hχ.contMDiffOn hy.1).continuousAt.continuousWithinAt
  have hc' := hc.inv₀ (fun y hy => hy.2)
  have hM := ((contDiffOn_negativeCutoffMatrix g q hq hχ a b).continuousOn.mono
    (fun _ hy => hy.1)).clm_apply (hc'.smul hf.continuousOn)
  apply Measure.eqOn_open_of_ae_eq (μ := (volume : Measure EuStd)) _ hΩ hs.continuousOn hM
  apply (ae_restrict_iff' hΩ.measurableSet).mpr
  filter_upwards [hfAE, hsAE,
    negativeCutoffSymbolL2_chart_ae g q hm hq hχ a b hη hηa hηb u,
    chartL2_ae (F := negativeSpinors) (V := C.negativeCore.Fiber) I g a b hχ hχa hχb u,
    chartL2_ae (F := negativeSpinors) (V := C.negativeCore.Fiber) I g a b hη hηa hηb u]
    with y hfy hsy hSy hχy hηy
  intro hy
  have hyt : y ∈ chartTargetEuclid (I := I) a := by
    rcases hy.1 with ⟨z,hz,rfl⟩
    exact ⟨z,hz.1,rfl⟩
  have hone := hηone (chartInverse (I := I) a y) (subset_tsupport χ hy.2)
  rw [pushed_apply_of_mem I a _ hyt] at hχy hηy
  change _ = χ (chartInverse (I := I) a y) • _ at hχy
  change _ = η (chartInverse (I := I) a y) • _ at hηy
  rw [hone, one_smul] at hηy
  have hin : chartL2 (F := negativeSpinors) (V := C.negativeCore.Fiber)
      I g a b hη hηa hηb u y = (χ (chartInverse (I := I) a y))⁻¹ • f y := by
    rw [hηy,hfy,hχy,smul_smul,inv_mul_cancel₀ hy.2,one_smul]
  exact hsy.trans (hSy.trans (congrArg (negativeCutoffMatrix (C := C) g q hχ a b y) hin))

end IndexTheory.Index.Spin4.CutoffSymbolChart4
#lint- only unusedArguments simpNF synTaut
