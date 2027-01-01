import SpinCIndex.evidence.ProDiagonalCoefficientFamilyConsumer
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
namespace IndexTheory.SpinCIndex.ProDiagonalPolynomialTraceConsumer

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

private theorem trace_real_polynomial {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (U : ℕ → F →L[ℂ] F) (N : ℕ) (t a : ℝ) :
    ContinuousLinearMap.finiteComplexTrace (a • ∑ k ∈ Finset.range (N + 1), t ^ k • U k) =
      a • ∑ k ∈ Finset.range (N + 1), t ^ k • ContinuousLinearMap.finiteComplexTrace (U k) := by
  change ((ContinuousLinearMap.finiteComplexTrace (F := F)).restrictScalars ℝ)
    (a • ∑ k ∈ Finset.range (N + 1), t ^ k • U k) = _
  simp only [map_smul, map_sum]
  rfl

/-- The SAME coefficient family represents every original diagonal finite
parametrix and has smooth scalar polynomial trace for each order and time.
The trace identity retains the real heat prefactor and all coefficient powers. -/
theorem exists_localPositiveDiagonalPolynomial_trace_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℂ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, (K y).restrictScalars ℝ⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)))) :
    ∃ U : ℕ → ∀ p : d.centerDomain, C.positiveCore.Fiber p →L[ℂ] C.positiveCore.Fiber p,
      (∀ k p η, U k p η = localPositiveCutoffCoefficient d
        (fun y => (K y).restrictScalars ℝ) (fun _ => positiveChartCoframe C i p η) k p p) ∧
      (∀ k, ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun p : d.centerDomain =>
        ContinuousLinearMap.finiteComplexTrace (F := C.positiveCore.Fiber p) (U k p))) ∧
      (∀ N t (p : d.centerDomain) η,
        localPositiveParametrixTime d (fun y => (K y).restrictScalars ℝ)
          N (p, positiveChartCoframe C i p η) t p =
          (((4 * Real.pi * t) ^ 2)⁻¹ •
            ∑ k ∈ Finset.range (N + 1), t ^ k • U k p) η) ∧
      (∀ N t, ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun p : d.centerDomain =>
        ContinuousLinearMap.finiteComplexTrace (F := C.positiveCore.Fiber p)
          (((4 * Real.pi * t) ^ 2)⁻¹ • ∑ k ∈ Finset.range (N + 1), t ^ k • U k p))) ∧
      (∀ N t (p : d.centerDomain),
        ContinuousLinearMap.finiteComplexTrace (F := C.positiveCore.Fiber p)
          (((4 * Real.pi * t) ^ 2)⁻¹ • ∑ k ∈ Finset.range (N + 1), t ^ k • U k p) =
          ((4 * Real.pi * t) ^ 2)⁻¹ • ∑ k ∈ Finset.range (N + 1),
            t ^ k • ContinuousLinearMap.finiteComplexTrace (U k p)) := by
  obtain ⟨U, hU, htrace, hpoly⟩ := exists_localPositiveDiagonalCoefficient_family d hcov hK
  refine ⟨U, hU, htrace, hpoly, ?_, ?_⟩
  · intro N t
    simp_rw [trace_real_polynomial]
    have hterm (k : ℕ) : ContMDiff I 𝓘(ℝ, ℂ) ∞
        (fun p : d.centerDomain => t ^ k • ContinuousLinearMap.finiteComplexTrace
          (F := C.positiveCore.Fiber p) (U k p)) :=
      (show ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun _ : d.centerDomain => t ^ k)
        from contMDiff_const).smul (htrace k)
    exact (show ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun _ : d.centerDomain => ((4 * Real.pi * t) ^ 2)⁻¹)
      from contMDiff_const).smul (contMDiff_finsetSum (fun k _ => hterm k))
  · intro N t p
    exact trace_real_polynomial (fun k => U k p) N t _

#check @exists_localPositiveDiagonalPolynomial_trace_smooth
#print axioms exists_localPositiveDiagonalPolynomial_trace_smooth

/-- The SAME coefficient family represents every original diagonal finite
parametrix and has smooth scalar polynomial trace for each order and time.
The trace identity retains the real heat prefactor and all coefficient powers. -/
theorem exists_localNegativeDiagonalPolynomial_trace_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℂ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, (K y).restrictScalars ℝ⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)))) :
    ∃ U : ℕ → ∀ p : d.centerDomain, C.negativeCore.Fiber p →L[ℂ] C.negativeCore.Fiber p,
      (∀ k p η, U k p η = localNegativeCutoffCoefficient d
        (fun y => (K y).restrictScalars ℝ) (fun _ => negativeChartCoframe C i p η) k p p) ∧
      (∀ k, ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun p : d.centerDomain =>
        ContinuousLinearMap.finiteComplexTrace (F := C.negativeCore.Fiber p) (U k p))) ∧
      (∀ N t (p : d.centerDomain) η,
        localNegativeParametrixTime d (fun y => (K y).restrictScalars ℝ)
          N (p, negativeChartCoframe C i p η) t p =
          (((4 * Real.pi * t) ^ 2)⁻¹ •
            ∑ k ∈ Finset.range (N + 1), t ^ k • U k p) η) ∧
      (∀ N t, ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun p : d.centerDomain =>
        ContinuousLinearMap.finiteComplexTrace (F := C.negativeCore.Fiber p)
          (((4 * Real.pi * t) ^ 2)⁻¹ • ∑ k ∈ Finset.range (N + 1), t ^ k • U k p))) ∧
      (∀ N t (p : d.centerDomain),
        ContinuousLinearMap.finiteComplexTrace (F := C.negativeCore.Fiber p)
          (((4 * Real.pi * t) ^ 2)⁻¹ • ∑ k ∈ Finset.range (N + 1), t ^ k • U k p) =
          ((4 * Real.pi * t) ^ 2)⁻¹ • ∑ k ∈ Finset.range (N + 1),
            t ^ k • ContinuousLinearMap.finiteComplexTrace (U k p)) := by
  obtain ⟨U, hU, htrace, hpoly⟩ := exists_localNegativeDiagonalCoefficient_family d hcov hK
  refine ⟨U, hU, htrace, hpoly, ?_, ?_⟩
  · intro N t
    simp_rw [trace_real_polynomial]
    have hterm (k : ℕ) : ContMDiff I 𝓘(ℝ, ℂ) ∞
        (fun p : d.centerDomain => t ^ k • ContinuousLinearMap.finiteComplexTrace
          (F := C.negativeCore.Fiber p) (U k p)) :=
      (show ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun _ : d.centerDomain => t ^ k)
        from contMDiff_const).smul (htrace k)
    exact (show ContMDiff I 𝓘(ℝ, ℝ) ∞
      (fun _ : d.centerDomain => ((4 * Real.pi * t) ^ 2)⁻¹)
      from contMDiff_const).smul (contMDiff_finsetSum (fun k _ => hterm k))
  · intro N t p
    exact trace_real_polynomial (fun k => U k p) N t _

#check @exists_localNegativeDiagonalPolynomial_trace_smooth
#print axioms exists_localNegativeDiagonalPolynomial_trace_smooth

end IndexTheory.SpinCIndex.ProDiagonalPolynomialTraceConsumer
