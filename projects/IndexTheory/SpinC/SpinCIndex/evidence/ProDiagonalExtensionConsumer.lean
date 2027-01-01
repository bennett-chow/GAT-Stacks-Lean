import SpinCIndex.evidence.ProDiagonalPolynomialTraceConsumer
/-! One original diagonal coefficient family for every truncation order. -/

noncomputable section
open Bundle DifferentialGeometry Set
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProMetricCoframeFamilyConsumer
open IndexTheory.SpinCIndex.ProFramedBranchConsumer
open IndexTheory.SpinCIndex.ProFramedDensityConsumer
open IndexTheory.SpinCIndex.ProFramedParameterConsumer
open IndexTheory.SpinCIndex.ProOriginalCoordinateFamilyConsumer
open scoped Manifold ContDiff Topology
open IndexTheory.SpinCIndex.ProOriginalFramedFamilyConsumer
open IndexTheory.SpinCIndex.ProOpenParameterCutoffConsumer
open IndexTheory.SpinCIndex.ProOriginalLocalFamilyConsumer
open IndexTheory.SpinCIndex.ProLocalFamilyDataConsumer
open IndexTheory.SpinCIndex.ProCocycleColumnConsumer
open IndexTheory.SpinCIndex.ProLocalFrameDataConsumer
open IndexTheory.SpinCIndex.ProFramedSliceConsumer
open IndexTheory.SpinCIndex.ProLocalChartConsumer
open IndexTheory.SpinCIndex.ProLocalCoefficientDataConsumer
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open IndexTheory.SpinCIndex.ProLocalNativeCoefficientConsumer
open IndexTheory.SpinCIndex.ProComplexConnectionConsumer
open IndexTheory.SpinCIndex.ProLocalComplexCoefficientConsumer
open IndexTheory.SpinCIndex.ProLocalDiagonalColumnConsumer
open IndexTheory.SpinCIndex.ProLocalDiagonalTraceConsumer
open IndexTheory.SpinCIndex.ProDiagonalParametrixConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixTimeConsumer
open IndexTheory.SpinCIndex.ProDiagonalCoefficientFamilyConsumer
open IndexTheory.SpinCIndex.ProDiagonalPolynomialTraceConsumer
namespace IndexTheory.SpinCIndex.ProDiagonalExtensionConsumer

private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
private local instance : NeZero (Module.finrank ℝ Model4) := ⟨by simp [Model4]⟩
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (fun p : M => TangentSpace I p)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle Model4 (fun p : M => TangentSpace I p)]
  (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
  (q : ∀ p, MetricTangentCoframe g p) {c : M}
  (B : DiagonalInverseBranch g hEnorm c)
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)


variable {g hEnorm q B A} {i : ι}

local instance : FiniteDimensional ℝ positiveSpinors := FiniteDimensional.trans ℝ ℂ positiveSpinors
local instance : FiniteDimensional ℝ negativeSpinors := FiniteDimensional.trans ℝ ℂ negativeSpinors
local instance : InnerProductSpace ℝ positiveSpinors := InnerProductSpace.rclikeToReal ℂ positiveSpinors
local instance : InnerProductSpace ℝ negativeSpinors := InnerProductSpace.rclikeToReal ℂ negativeSpinors
local instance : ∀ x, InnerProductSpace ℝ (C.positiveCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.positiveCore.Fiber x)
local instance : ∀ x, InnerProductSpace ℝ (C.negativeCore.Fiber x) := fun x =>
  InnerProductSpace.rclikeToReal ℂ (C.negativeCore.Fiber x)

local instance : ∀ y, FiniteDimensional ℂ (C.positiveCore.Fiber y) :=
  fun y => VectorBundle.finiteDimensional ℂ positiveSpinors C.positiveCore.Fiber y
local instance : ∀ y, FiniteDimensional ℂ (C.negativeCore.Fiber y) :=
  fun y => VectorBundle.finiteDimensional ℂ negativeSpinors C.negativeCore.Fiber y

/-- Extend the actual original diagonal coefficients by ZERO outside the
retained open center domain. On every subset of that domain, their traces and
all finite polynomial traces remain continuous. The original coefficient and
parametrix values are unchanged on every original center/source vector. -/
theorem exists_localPositiveDiagonalCoefficient_extension
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℂ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, (K y).restrictScalars ℝ⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (Kc : Set M) (hKc : Kc ⊆ d.centerDomain) :
    ∃ W : ℕ → ∀ x : M, C.positiveCore.Fiber x →L[ℂ] C.positiveCore.Fiber x,
      (∀ k (p : d.centerDomain) η, W k p η = localPositiveCutoffCoefficient d
        (fun y => (K y).restrictScalars ℝ) (fun _ => positiveChartCoframe C i p η) k p p) ∧
      (∀ k x, x ∉ d.centerDomain → W k x = 0) ∧
      (∀ k, ContinuousOn (fun x : M =>
        ContinuousLinearMap.finiteComplexTrace (F := C.positiveCore.Fiber x) (W k x)) Kc) ∧
      (∀ N t, ContinuousOn (fun x : M =>
        ContinuousLinearMap.finiteComplexTrace (F := C.positiveCore.Fiber x)
          (((4 * Real.pi * t) ^ 2)⁻¹ • ∑ k ∈ Finset.range (N + 1), t ^ k • W k x)) Kc) ∧
      (∀ N t (p : d.centerDomain) η,
        localPositiveParametrixTime d (fun y => (K y).restrictScalars ℝ)
          N (p, positiveChartCoframe C i p η) t p =
          (((4 * Real.pi * t) ^ 2)⁻¹ •
            ∑ k ∈ Finset.range (N + 1), t ^ k • W k p) η) := by
  classical
  obtain ⟨U, hU, htrace, hpoly, hpolytrace, _⟩ :=
    exists_localPositiveDiagonalPolynomial_trace_smooth d hcov hK
  let W : ℕ → ∀ x : M, C.positiveCore.Fiber x →L[ℂ] C.positiveCore.Fiber x :=
    fun k x => if hx : x ∈ d.centerDomain then U k ⟨x, hx⟩ else 0
  have hW (k : ℕ) (p : d.centerDomain) : W k p = U k p := by
    simp only [W, p.property, dite_true]
  let e : Kc → d.centerDomain := fun x => ⟨x, hKc x.property⟩
  have he : Continuous e := continuous_subtype_val.subtype_mk (fun x => hKc x.property)
  refine ⟨W, ?_, ?_, ?_, ?_, ?_⟩
  · intro k p η
    rw [hW]
    exact hU k p η
  · intro k x hx
    simp only [W, hx, dite_false]
  · intro k
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun x : Kc => ContinuousLinearMap.finiteComplexTrace
      (F := C.positiveCore.Fiber x) (W k x))
    convert (htrace k).continuous.comp he using 1
    funext x
    exact congrArg (ContinuousLinearMap.finiteComplexTrace (F := C.positiveCore.Fiber x))
      (hW k (e x))
  · intro N t
    let P (x : M) : C.positiveCore.Fiber x →L[ℂ] C.positiveCore.Fiber x :=
      ((4 * Real.pi * t) ^ 2)⁻¹ • ∑ k ∈ Finset.range (N + 1), t ^ k • W k x
    change ContinuousOn (fun x => ContinuousLinearMap.finiteComplexTrace (P x)) Kc
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun x : Kc => ContinuousLinearMap.finiteComplexTrace (P x))
    convert (hpolytrace N t).continuous.comp he using 1
    funext x
    have hW' (k : ℕ) : W k (x : M) = U k (e x) := hW k (e x)
    simp only [Function.comp_apply, P, hW']
  · intro N t p η
    simpa only [hW] using hpoly N t p η

#check @exists_localPositiveDiagonalCoefficient_extension
#print axioms exists_localPositiveDiagonalCoefficient_extension

/-- Extend the actual original diagonal coefficients by ZERO outside the
retained open center domain. On every subset of that domain, their traces and
all finite polynomial traces remain continuous. The original coefficient and
parametrix values are unchanged on every original center/source vector. -/
theorem exists_localNegativeDiagonalCoefficient_extension
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℂ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, (K y).restrictScalars ℝ⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (Kc : Set M) (hKc : Kc ⊆ d.centerDomain) :
    ∃ W : ℕ → ∀ x : M, C.negativeCore.Fiber x →L[ℂ] C.negativeCore.Fiber x,
      (∀ k (p : d.centerDomain) η, W k p η = localNegativeCutoffCoefficient d
        (fun y => (K y).restrictScalars ℝ) (fun _ => negativeChartCoframe C i p η) k p p) ∧
      (∀ k x, x ∉ d.centerDomain → W k x = 0) ∧
      (∀ k, ContinuousOn (fun x : M =>
        ContinuousLinearMap.finiteComplexTrace (F := C.negativeCore.Fiber x) (W k x)) Kc) ∧
      (∀ N t, ContinuousOn (fun x : M =>
        ContinuousLinearMap.finiteComplexTrace (F := C.negativeCore.Fiber x)
          (((4 * Real.pi * t) ^ 2)⁻¹ • ∑ k ∈ Finset.range (N + 1), t ^ k • W k x)) Kc) ∧
      (∀ N t (p : d.centerDomain) η,
        localNegativeParametrixTime d (fun y => (K y).restrictScalars ℝ)
          N (p, negativeChartCoframe C i p η) t p =
          (((4 * Real.pi * t) ^ 2)⁻¹ •
            ∑ k ∈ Finset.range (N + 1), t ^ k • W k p) η) := by
  classical
  obtain ⟨U, hU, htrace, hpoly, hpolytrace, _⟩ :=
    exists_localNegativeDiagonalPolynomial_trace_smooth d hcov hK
  let W : ℕ → ∀ x : M, C.negativeCore.Fiber x →L[ℂ] C.negativeCore.Fiber x :=
    fun k x => if hx : x ∈ d.centerDomain then U k ⟨x, hx⟩ else 0
  have hW (k : ℕ) (p : d.centerDomain) : W k p = U k p := by
    simp only [W, p.property, dite_true]
  let e : Kc → d.centerDomain := fun x => ⟨x, hKc x.property⟩
  have he : Continuous e := continuous_subtype_val.subtype_mk (fun x => hKc x.property)
  refine ⟨W, ?_, ?_, ?_, ?_, ?_⟩
  · intro k p η
    rw [hW]
    exact hU k p η
  · intro k x hx
    simp only [W, hx, dite_false]
  · intro k
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun x : Kc => ContinuousLinearMap.finiteComplexTrace
      (F := C.negativeCore.Fiber x) (W k x))
    convert (htrace k).continuous.comp he using 1
    funext x
    exact congrArg (ContinuousLinearMap.finiteComplexTrace (F := C.negativeCore.Fiber x))
      (hW k (e x))
  · intro N t
    let P (x : M) : C.negativeCore.Fiber x →L[ℂ] C.negativeCore.Fiber x :=
      ((4 * Real.pi * t) ^ 2)⁻¹ • ∑ k ∈ Finset.range (N + 1), t ^ k • W k x
    change ContinuousOn (fun x => ContinuousLinearMap.finiteComplexTrace (P x)) Kc
    apply continuousOn_iff_continuous_domRestrict.mpr
    change Continuous (fun x : Kc => ContinuousLinearMap.finiteComplexTrace (P x))
    convert (hpolytrace N t).continuous.comp he using 1
    funext x
    have hW' (k : ℕ) : W k (x : M) = U k (e x) := hW k (e x)
    simp only [Function.comp_apply, P, hW']
  · intro N t p η
    simpa only [hW] using hpoly N t p η

#check @exists_localNegativeDiagonalCoefficient_extension
#print axioms exists_localNegativeDiagonalCoefficient_extension

end IndexTheory.SpinCIndex.ProDiagonalExtensionConsumer
