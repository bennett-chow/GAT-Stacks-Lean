import IndexTheory.Index.FirstOrderClassicalDistribution
import IndexTheory.Index.SpinorGreen4
import IndexTheory.Index.SpinorChartCoefficients4
import IndexTheory.Index.HermitianSectionChartL2
import IndexTheory.Index.SpinorChartGraphReconstruction4
import IndexTheory.Index.SpinorChartWeightedDistribution4

/-! Actual geometric-reference formal-transpose matching, derived from the
original Green theorem and local distribution uniqueness. Honest chart cutoff
and coefficient extension agreement are retained. No weak equation, geometric
operator match, or integrability conclusion is an input. -/
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 256
namespace IndexTheory.Index.WeakEquationAETransport
open MeasureTheory Filter Set FirstOrderGraphMollification WeightedFirstOrderDistribution
open scoped ContDiff
variable {E V W κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype κ]
/-- The exact local scalar-test equation is independent of representatives of
both original L2 classes; no regularity of those representatives is assumed. -/
theorem weakEquationOn_congr_ae (μ : Measure E) (Ω : Set E)
    (a : κ → E → V →L[ℝ] W) (b : E → V →L[ℝ] W) (v : κ → E)
    {u u' : E → V} {f f' : E → W}
    (hu : u =ᵐ[μ] u') (hf : f =ᵐ[μ] f')
    (hw : WeakEquationOn μ Ω a b v u f) : WeakEquationOn μ Ω a b v u' f' := by
  intro φ hφ hc ht
  have hf' : (∫ x, φ x • f' x ∂μ) = ∫ x, φ x • f x ∂μ := by
    apply integral_congr_ae
    filter_upwards [hf] with x hx
    rw [hx]
  have he (k : E → V →L[ℝ] W) (c : E → ℝ) :
      (∫ x, c x • k x (u' x) ∂μ) = ∫ x, c x • k x (u x) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hu] with x hx
    rw [hx]
  rw [hf']
  simp_rw [he]
  exact hw φ hφ hc ht
end IndexTheory.Index.WeakEquationAETransport

namespace IndexTheory.Index.Spin4.ChartFormalTranspose4
open Bundle Filter Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionChartL2 ChartCoefficients4
open FirstOrderGraphMollification WeightedFirstOrderDistribution FirstOrderClassicalDistribution
open WeakDirac4 BundleDiracComposition4
open scoped Manifold ContDiff Topology
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
local notation "dirs" => (fun j : Fin (Module.finrank ℝ E4) => EuclideanSpace.single j (1 : ℝ))
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)

omit [I.Boundaryless] in
/-- The actual original Riemannian density is smooth on the actual common
base and bundle chart domain in EuStd coordinates. -/
theorem contDiffOn_chartWeight (a b : M) :
    ContDiffOn ℝ ∞ (fun y => chartDensity g a (chartInverse (I := I) a y))
      (chartCoefficientDomain (C := C) a b) := by
  exact (chartDensityOnE_contDiffOn g a).comp
    toEuclidean.symm.contDiff.contDiffOn
    (fun y hy => ((mem_chartCoefficientDomain (C := C) a b y).mp hy).1)

omit [I.Boundaryless] in
/-- The same original chart density is strictly positive on the actual chart
domain; this is the positivity needed when undoing the weight. -/
theorem chartWeight_pos (a b : M) {y : EuStd}
    (hy : y ∈ chartCoefficientDomain (C := C) a b) :
    0 < chartDensity g a (chartInverse (I := I) a y) := by
  exact chartDensity_pos g a
    (DifferentialGeometry.Tensor.Coordinates.extChartAt_symm_mem_trivializationAt_baseSet
      (I := I) a ((mem_chartCoefficientDomain (C := C) a b y).mp hy).1)

open ChartWeightedDistribution4
private local instance realPositive : InnerProductSpace ℝ positiveSpinors :=
  InnerProductSpace.rclikeToReal ℂ positiveSpinors
private local instance realNegative : InnerProductSpace ℝ negativeSpinors :=
  InnerProductSpace.rclikeToReal ℂ negativeSpinors
variable [T2Space M] [CompactSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  (q : ι → ∀ x, MetricTangentCoframe g x)
  (hmatch : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Genuine reference matching. The weak equation is derived from the actual
geometric Green identity; the input and output are the original smooth section
and its original Dirac image. Only honest cutoff and coefficient extension
agreement data are supplied. -/
theorem positive_reference_formalTranspose_match
    (a b : M) {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (Ω : Set EuStd) (hΩ : IsOpen Ω) (hΩdom : Ω ⊆ chartCoefficientDomain (C := C) a b)
    (hone : ∀ y ∈ Ω, η (chartInverse (I := I) a y) = 1)
    (extA : Fin (Module.finrank ℝ E4) → EuStd → negativeSpinors →L[ℝ] positiveSpinors)
    (extB : EuStd → negativeSpinors →L[ℝ] positiveSpinors)
    (hA : ∀ j, ContDiff ℝ 1 (extA j)) (hB : Continuous extB)
    (heA : ∀ j y, y ∈ Ω → extA j y = negativePrincipalCoefficient (C := C) g q a b j y)
    (heB : ∀ y, y ∈ Ω → extB y =
      negativeZerothCoefficient (geometricForms g q hmatch hq) g q a b y)
    (s : PositiveSmoothL2 C g) :
    let A := geometricForms g q hmatch hq
    let R := geometricForms_regularity g q hmatch hq
    let σ := chartCoordinatesLinear I a b η (toSection I _ s)
    let τ := chartCoordinatesLinear I a b η (toSection I _ (positiveTestOperator A g q hmatch R s))
    EqOn (firstOrder (transposePrincipal extA) (transposeZero extA extB dirs) dirs
      (fun y => chartWeight g a y • σ y)) (fun y => chartWeight g a y • τ y) Ω := by
  dsimp only
  let A := geometricForms g q hmatch hq
  let R := geometricForms_regularity g q hmatch hq
  let t := positiveTestOperator A g q hmatch R s
  let σ := chartCoordinatesLinear I a b η (toSection I _ s)
  let τ := chartCoordinatesLinear I a b η (toSection I _ t)
  have hsAE : (chartL2 I g a b hη hηa hηb (positiveSmoothEmbedding C g s) : EuStd → positiveSpinors)
      =ᵐ[volume] σ := by
    have he : chartL2 I g a b hη hηa hηb (positiveSmoothEmbedding C g s) =
        smoothChartL2 I g a b hη hηa hηb s :=
      chartL2_smoothEmbedding (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g a b hη hηa hηb s
    have heAE : (chartL2 I g a b hη hηa hηb (positiveSmoothEmbedding C g s) : EuStd → positiveSpinors)
        =ᵐ[volume] (smoothChartL2 I g a b hη hηa hηb s : EuStd → positiveSpinors) :=
      Eventually.of_forall fun y => congrArg
        (fun v : Lp positiveSpinors 2 (volume : Measure EuStd) => v y) he
    exact heAE.trans (chartCoordinates_memLp I a b hη hηa hηb (toSection I _ s)).coeFn_toLp
  have htAE : (chartL2 I g a b hη hηa hηb (negativeSmoothEmbedding C g t) : EuStd → negativeSpinors)
      =ᵐ[volume] τ := by
    have he : chartL2 I g a b hη hηa hηb (negativeSmoothEmbedding C g t) =
        smoothChartL2 I g a b hη hηa hηb t :=
      chartL2_smoothEmbedding (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g a b hη hηa hηb t
    have heAE : (chartL2 I g a b hη hηa hηb (negativeSmoothEmbedding C g t) : EuStd → negativeSpinors)
        =ᵐ[volume] (smoothChartL2 I g a b hη hηa hηb t : EuStd → negativeSpinors) :=
      Eventually.of_forall fun y => congrArg
        (fun v : Lp negativeSpinors 2 (volume : Measure EuStd) => v y) he
    exact heAE.trans (chartCoordinates_memLp I a b hη hηa hηb (toSection I _ t)).coeFn_toLp
  have hw := plusTransposeGraph_weighted_weakEquationOn A g q hmatch R a b hη hηa hηb
    Ω hΩdom hone extA extB hA hB heA heB
    (DiracGreen4.smooth_mem_plusTransposeGraph g q hmatch hq s)
  have hσAE : (fun y => chartWeight g a y • chartL2 I g a b hη hηa hηb
      (positiveSmoothEmbedding C g s) y) =ᵐ[volume] (fun y => chartWeight g a y • σ y) := by
    filter_upwards [hsAE] with y hy
    rw [hy]
  have hτAE : (fun y => chartWeight g a y • chartL2 I g a b hη hηa hηb
      (negativeSmoothEmbedding C g t) y) =ᵐ[volume] (fun y => chartWeight g a y • τ y) := by
    filter_upwards [htAE] with y hy
    rw [hy]
  have hw' := WeakEquationAETransport.weakEquationOn_congr_ae volume Ω
    (transposePrincipal extA) (transposeZero extA extB dirs) dirs hσAE hτAE hw
  have hσ : ContDiff ℝ ∞ σ := chartCoordinates_contDiff I a b hη hηa hηb (toSection I _ s)
  have hτ : ContDiff ℝ ∞ τ := chartCoordinates_contDiff I a b hη hηa hηb (toSection I _ t)
  have hweight : ContDiffOn ℝ ∞ (chartWeight g a) Ω :=
    (contDiffOn_chartWeight (C := C) g a b).mono hΩdom
  have he := eqOn_firstOrder_of_weakEquationOn volume hΩ
    (fun j => (contDiff_transposePrincipal hA j).contDiffOn)
    (continuous_transposeZero hA hB dirs).continuousOn dirs
    ((hweight.smul hσ.contDiffOn).of_le (by simp))
    (hweight.continuousOn.smul hτ.continuous.continuousOn) hw'
  exact fun y hy => (he hy).symm

set_option backward.isDefEq.respectTransparency false in
/-- Genuine reference matching. The weak equation is derived from the actual
geometric Green identity; the input and output are the original smooth section
and its original Dirac image. Only honest cutoff and coefficient extension
agreement data are supplied. -/
theorem negative_reference_formalTranspose_match
    (a b : M) {η : M → ℝ} (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (Ω : Set EuStd) (hΩ : IsOpen Ω) (hΩdom : Ω ⊆ chartCoefficientDomain (C := C) a b)
    (hone : ∀ y ∈ Ω, η (chartInverse (I := I) a y) = 1)
    (extA : Fin (Module.finrank ℝ E4) → EuStd → positiveSpinors →L[ℝ] negativeSpinors)
    (extB : EuStd → positiveSpinors →L[ℝ] negativeSpinors)
    (hA : ∀ j, ContDiff ℝ 1 (extA j)) (hB : Continuous extB)
    (heA : ∀ j y, y ∈ Ω → extA j y = positivePrincipalCoefficient (C := C) g q a b j y)
    (heB : ∀ y, y ∈ Ω → extB y =
      positiveZerothCoefficient (geometricForms g q hmatch hq) g q a b y)
    (s : NegativeSmoothL2 C g) :
    let A := geometricForms g q hmatch hq
    let R := geometricForms_regularity g q hmatch hq
    let σ := chartCoordinatesLinear I a b η (toSection I _ s)
    let τ := chartCoordinatesLinear I a b η (toSection I _ (negativeTestOperator A g q hmatch R s))
    EqOn (firstOrder (transposePrincipal extA) (transposeZero extA extB dirs) dirs
      (fun y => chartWeight g a y • σ y)) (fun y => chartWeight g a y • τ y) Ω := by
  dsimp only
  let A := geometricForms g q hmatch hq
  let R := geometricForms_regularity g q hmatch hq
  let t := negativeTestOperator A g q hmatch R s
  let σ := chartCoordinatesLinear I a b η (toSection I _ s)
  let τ := chartCoordinatesLinear I a b η (toSection I _ t)
  have hsAE : (chartL2 I g a b hη hηa hηb (negativeSmoothEmbedding C g s) : EuStd → negativeSpinors)
      =ᵐ[volume] σ := by
    have he : chartL2 I g a b hη hηa hηb (negativeSmoothEmbedding C g s) =
        smoothChartL2 I g a b hη hηa hηb s :=
      chartL2_smoothEmbedding (F := negativeSpinors) (V := C.negativeCore.Fiber)
        I g a b hη hηa hηb s
    have heAE : (chartL2 I g a b hη hηa hηb (negativeSmoothEmbedding C g s) : EuStd → negativeSpinors)
        =ᵐ[volume] (smoothChartL2 I g a b hη hηa hηb s : EuStd → negativeSpinors) :=
      Eventually.of_forall fun y => congrArg
        (fun v : Lp negativeSpinors 2 (volume : Measure EuStd) => v y) he
    exact heAE.trans (chartCoordinates_memLp I a b hη hηa hηb (toSection I _ s)).coeFn_toLp
  have htAE : (chartL2 I g a b hη hηa hηb (positiveSmoothEmbedding C g t) : EuStd → positiveSpinors)
      =ᵐ[volume] τ := by
    have he : chartL2 I g a b hη hηa hηb (positiveSmoothEmbedding C g t) =
        smoothChartL2 I g a b hη hηa hηb t :=
      chartL2_smoothEmbedding (F := positiveSpinors) (V := C.positiveCore.Fiber)
        I g a b hη hηa hηb t
    have heAE : (chartL2 I g a b hη hηa hηb (positiveSmoothEmbedding C g t) : EuStd → positiveSpinors)
        =ᵐ[volume] (smoothChartL2 I g a b hη hηa hηb t : EuStd → positiveSpinors) :=
      Eventually.of_forall fun y => congrArg
        (fun v : Lp positiveSpinors 2 (volume : Measure EuStd) => v y) he
    exact heAE.trans (chartCoordinates_memLp I a b hη hηa hηb (toSection I _ t)).coeFn_toLp
  have hw := minusTransposeGraph_weighted_weakEquationOn A g q hmatch R a b hη hηa hηb
    Ω hΩdom hone extA extB hA hB heA heB
    (DiracGreen4.smooth_mem_minusTransposeGraph g q hmatch hq s)
  have hσAE : (fun y => chartWeight g a y • chartL2 I g a b hη hηa hηb
      (negativeSmoothEmbedding C g s) y) =ᵐ[volume] (fun y => chartWeight g a y • σ y) := by
    filter_upwards [hsAE] with y hy
    rw [hy]
  have hτAE : (fun y => chartWeight g a y • chartL2 I g a b hη hηa hηb
      (positiveSmoothEmbedding C g t) y) =ᵐ[volume] (fun y => chartWeight g a y • τ y) := by
    filter_upwards [htAE] with y hy
    rw [hy]
  have hw' := WeakEquationAETransport.weakEquationOn_congr_ae volume Ω
    (transposePrincipal extA) (transposeZero extA extB dirs) dirs hσAE hτAE hw
  have hσ : ContDiff ℝ ∞ σ := chartCoordinates_contDiff I a b hη hηa hηb (toSection I _ s)
  have hτ : ContDiff ℝ ∞ τ := chartCoordinates_contDiff I a b hη hηa hηb (toSection I _ t)
  have hweight : ContDiffOn ℝ ∞ (chartWeight g a) Ω :=
    (contDiffOn_chartWeight (C := C) g a b).mono hΩdom
  have he := eqOn_firstOrder_of_weakEquationOn volume hΩ
    (fun j => (contDiff_transposePrincipal hA j).contDiffOn)
    (continuous_transposeZero hA hB dirs).continuousOn dirs
    ((hweight.smul hσ.contDiffOn).of_le (by simp))
    (hweight.continuousOn.smul hτ.continuous.continuousOn) hw'
  exact fun y hy => (he hy).symm

end IndexTheory.Index.Spin4.ChartFormalTranspose4

namespace IndexTheory.Index.Spin4.ChartFormalTranspose4.CompactTest
open Bundle Filter Set Manifold MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.Sobolev.Chart
open HermitianSectionL2 HermitianSectionChartL2 ChartCoefficients4
open FirstOrderGraphMollification WeightedFirstOrderDistribution FirstOrderClassicalDistribution
open WeakDirac4 BundleDiracComposition4
open scoped Manifold ContDiff Topology
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "EuStd" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E4))
local notation "dirs" => (fun j : Fin (Module.finrank ℝ E4) => EuclideanSpace.single j (1 : ℝ))
private local instance : NormedAddCommGroup positiveSpinors := inferInstance
private local instance : InnerProductSpace ℂ positiveSpinors := inferInstance
private local instance : NormedSpace ℝ positiveSpinors := inferInstance
private local instance : NormedAddCommGroup negativeSpinors := inferInstance
private local instance : InnerProductSpace ℂ negativeSpinors := inferInstance
private local instance : NormedSpace ℝ negativeSpinors := inferInstance
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} {C : SpinCCocycle4 I M ι}
  (g : SmoothRiemannianMetric I M)

open ChartWeightedDistribution4
private local instance realPositive : InnerProductSpace ℝ positiveSpinors :=
  InnerProductSpace.rclikeToReal ℂ positiveSpinors
private local instance realNegative : InnerProductSpace ℝ negativeSpinors :=
  InnerProductSpace.rclikeToReal ℂ negativeSpinors
variable [T2Space M] [CompactSpace M] [SigmaCompactSpace M] [BoundarylessManifold I M]
  (q : ι → ∀ x, MetricTangentCoframe g x)
  (hmatch : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : E4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
      (C.baseSet i))
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open ChartFormalTranspose4 WeakChartTranspose4 ChartGraphReconstruction4

set_option backward.isDefEq.respectTransparency false in
/-- Whole EuStd identity for a genuine original compact chart-test spinor. No
weak equation or formal-transpose matching is assumed by this consumer. -/
theorem positive_compact_test_match (a b : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (Ω : Set EuStd) (hΩ : IsOpen Ω) (hΩdom : Ω ⊆ chartCoefficientDomain (C := C) a b)
    (hone : ∀ y ∈ Ω, η (chartInverse (I := I) a y) = 1)
    (extA : Fin (Module.finrank ℝ E4) → EuStd → negativeSpinors →L[ℝ] positiveSpinors)
    (extB : EuStd → negativeSpinors →L[ℝ] positiveSpinors)
    (hA : ∀ j, ContDiff ℝ 1 (extA j)) (hB : Continuous extB)
    (heA : ∀ j y, y ∈ Ω → extA j y = negativePrincipalCoefficient (C := C) g q a b j y)
    (heB : ∀ y, y ∈ Ω → extB y =
      negativeZerothCoefficient (geometricForms g q hmatch hq) g q a b y)
    (ψ : EuStd → positiveSpinors) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (ht : tsupport ψ ⊆ Ω) :
    firstOrder (transposePrincipal extA) (transposeZero extA extB dirs) dirs
      (fun y => chartWeight g a y • ψ y) =
    fun y => chartWeight g a y • firstOrder (positivePrincipalCoefficient (C := C) g q a b)
      (positiveZerothCoefficient (geometricForms g q hmatch hq) g q a b) dirs ψ y := by
  let A := geometricForms g q hmatch hq
  let R := geometricForms_regularity g q hmatch hq
  let ψE := ψ ∘ toEuclidean
  have hsE : ContDiff ℝ ∞ ψE := hs.comp toEuclidean.contDiff
  have hcE : HasCompactSupport ψE := hc.comp_homeomorph toEuclidean.toHomeomorph
  have hsupp := test_support_comp_toEuclidean (C := C) a b (ht.trans hΩdom)
  have heTest : ∀ x ∈ (extChartAt I a).symm '' tsupport ψE, η x = 1 := by
    rintro x ⟨z,hz,rfl⟩
    have hz' : toEuclidean z ∈ tsupport ψ := by
      change z ∈ tsupport (ψ ∘ toEuclidean) at hz
      have he : tsupport (ψ ∘ toEuclidean) = toEuclidean ⁻¹' tsupport ψ :=
        tsupport_comp_eq_preimage ψ toEuclidean.toHomeomorph
      rw [he] at hz
      exact hz
    simpa only [chartInverse,ContinuousLinearEquiv.symm_apply_apply] using hone _ (ht hz')
  let s := positiveChartTest g a b ψE hsE hcE hsupp.1 hsupp.2
  have hσ : chartCoordinatesLinear I a b η (toSection I _ s) = ψ := by
    have hh := ChartTestReconstruction.chartCoordinates_liftTest (F := positiveSpinors)
      (V := C.positiveCore.Fiber) I g a b ψE hsE hcE hsupp.1 hsupp.2 η heTest
    simpa only [s,positiveChartTest,ChartTestReconstruction.liftTest,ψE,
      Function.comp_def,ContinuousLinearEquiv.apply_symm_apply] using hh
  have hτ : chartCoordinatesLinear I a b η (toSection I _ (positiveTestOperator A g q hmatch R s)) =
      firstOrder (positivePrincipalCoefficient (C := C) g q a b)
        (positiveZerothCoefficient A g q a b) dirs ψ := by
    have hh := positiveChartTest_output_coordinates A g q hmatch R a b ψE hsE hcE
      hsupp.1 hsupp.2 η heTest
    apply hh.trans
    funext y
    simpa only [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply] using
      positiveChartExpression_supported_eq A g q a b ψ (ht.trans hΩdom) (toEuclidean.symm y)
  have hm := positive_reference_formalTranspose_match g q hmatch hq a b hη hηa hηb Ω hΩ hΩdom
    hone extA extB hA hB heA heB s
  dsimp only at hm
  change EqOn (firstOrder (transposePrincipal extA) (transposeZero extA extB dirs) dirs
    (fun y => chartWeight g a y • chartCoordinatesLinear I a b η (toSection I _ s) y))
    (fun y => chartWeight g a y • chartCoordinatesLinear I a b η
      (toSection I _ (positiveTestOperator A g q hmatch R s)) y) Ω at hm
  rw [hσ,hτ] at hm
  funext y
  by_cases hy : y ∈ Ω
  · exact hm hy
  · have hn : y ∉ tsupport ψ := fun h => hy (ht h)
    have hnw : y ∉ tsupport (fun z => chartWeight g a z • ψ z) :=
      fun h => hn ((tsupport_smul_subset_right (chartWeight g a) ψ) h)
    simp only [firstOrder, fderiv_of_notMem_tsupport ℝ hnw,
      fderiv_of_notMem_tsupport ℝ hn, image_eq_zero_of_notMem_tsupport hn,
      zero_apply,map_zero,smul_zero,Finset.sum_const_zero,add_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Whole EuStd identity for a genuine original compact chart-test spinor. No
weak equation or formal-transpose matching is assumed by this consumer. -/
theorem negative_compact_test_match (a b : M) {η : M → ℝ}
    (hη : ContMDiff I 𝓘(ℝ,ℝ) ∞ η)
    (hηa : tsupport η ⊆ (chartAt H a).source)
    (hηb : tsupport η ⊆ C.baseSet (C.indexAt b))
    (Ω : Set EuStd) (hΩ : IsOpen Ω) (hΩdom : Ω ⊆ chartCoefficientDomain (C := C) a b)
    (hone : ∀ y ∈ Ω, η (chartInverse (I := I) a y) = 1)
    (extA : Fin (Module.finrank ℝ E4) → EuStd → positiveSpinors →L[ℝ] negativeSpinors)
    (extB : EuStd → positiveSpinors →L[ℝ] negativeSpinors)
    (hA : ∀ j, ContDiff ℝ 1 (extA j)) (hB : Continuous extB)
    (heA : ∀ j y, y ∈ Ω → extA j y = positivePrincipalCoefficient (C := C) g q a b j y)
    (heB : ∀ y, y ∈ Ω → extB y =
      positiveZerothCoefficient (geometricForms g q hmatch hq) g q a b y)
    (ψ : EuStd → negativeSpinors) (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (ht : tsupport ψ ⊆ Ω) :
    firstOrder (transposePrincipal extA) (transposeZero extA extB dirs) dirs
      (fun y => chartWeight g a y • ψ y) =
    fun y => chartWeight g a y • firstOrder (negativePrincipalCoefficient (C := C) g q a b)
      (negativeZerothCoefficient (geometricForms g q hmatch hq) g q a b) dirs ψ y := by
  let A := geometricForms g q hmatch hq
  let R := geometricForms_regularity g q hmatch hq
  let ψE := ψ ∘ toEuclidean
  have hsE : ContDiff ℝ ∞ ψE := hs.comp toEuclidean.contDiff
  have hcE : HasCompactSupport ψE := hc.comp_homeomorph toEuclidean.toHomeomorph
  have hsupp := test_support_comp_toEuclidean (C := C) a b (ht.trans hΩdom)
  have heTest : ∀ x ∈ (extChartAt I a).symm '' tsupport ψE, η x = 1 := by
    rintro x ⟨z,hz,rfl⟩
    have hz' : toEuclidean z ∈ tsupport ψ := by
      change z ∈ tsupport (ψ ∘ toEuclidean) at hz
      have he : tsupport (ψ ∘ toEuclidean) = toEuclidean ⁻¹' tsupport ψ :=
        tsupport_comp_eq_preimage ψ toEuclidean.toHomeomorph
      rw [he] at hz
      exact hz
    simpa only [chartInverse,ContinuousLinearEquiv.symm_apply_apply] using hone _ (ht hz')
  let s := negativeChartTest g a b ψE hsE hcE hsupp.1 hsupp.2
  have hσ : chartCoordinatesLinear I a b η (toSection I _ s) = ψ := by
    have hh := ChartTestReconstruction.chartCoordinates_liftTest (F := negativeSpinors)
      (V := C.negativeCore.Fiber) I g a b ψE hsE hcE hsupp.1 hsupp.2 η heTest
    simpa only [s,negativeChartTest,ChartTestReconstruction.liftTest,ψE,
      Function.comp_def,ContinuousLinearEquiv.apply_symm_apply] using hh
  have hτ : chartCoordinatesLinear I a b η (toSection I _ (negativeTestOperator A g q hmatch R s)) =
      firstOrder (negativePrincipalCoefficient (C := C) g q a b)
        (negativeZerothCoefficient A g q a b) dirs ψ := by
    have hh := negativeChartTest_output_coordinates A g q hmatch R a b ψE hsE hcE
      hsupp.1 hsupp.2 η heTest
    apply hh.trans
    funext y
    simpa only [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply] using
      negativeChartExpression_supported_eq A g q a b ψ (ht.trans hΩdom) (toEuclidean.symm y)
  have hm := negative_reference_formalTranspose_match g q hmatch hq a b hη hηa hηb Ω hΩ hΩdom
    hone extA extB hA hB heA heB s
  dsimp only at hm
  change EqOn (firstOrder (transposePrincipal extA) (transposeZero extA extB dirs) dirs
    (fun y => chartWeight g a y • chartCoordinatesLinear I a b η (toSection I _ s) y))
    (fun y => chartWeight g a y • chartCoordinatesLinear I a b η
      (toSection I _ (negativeTestOperator A g q hmatch R s)) y) Ω at hm
  rw [hσ,hτ] at hm
  funext y
  by_cases hy : y ∈ Ω
  · exact hm hy
  · have hn : y ∉ tsupport ψ := fun h => hy (ht h)
    have hnw : y ∉ tsupport (fun z => chartWeight g a z • ψ z) :=
      fun h => hn ((tsupport_smul_subset_right (chartWeight g a) ψ) h)
    simp only [firstOrder, fderiv_of_notMem_tsupport ℝ hnw,
      fderiv_of_notMem_tsupport ℝ hn, image_eq_zero_of_notMem_tsupport hn,
      zero_apply,map_zero,smul_zero,Finset.sum_const_zero,add_zero]

end IndexTheory.Index.Spin4.ChartFormalTranspose4.CompactTest
