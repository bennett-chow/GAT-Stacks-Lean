import SpinCIndex.evidence.ProLocalChartConsumer
import SpinCIndex.evidence.ProLocalCoefficientDataConsumer
import IndexTheory.SpinCIndex.ExponentialCoefficientTransport
import IndexTheory.SpinCIndex.TransportCoefficientLocality
import SpinCIndex.evidence.ProFramedSliceConsumer
import SpinCIndex.evidence.ProLocalFrameDataConsumer
import SpinCIndex.evidence.ProLocalFamilyDataConsumer

/-! SAME-chart identification of actual family and native transport coefficients.

Locality compares the unchanged recursions on the real chart target. No new
frame, inverse, normalized density or coefficient is silently substituted. -/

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
namespace IndexTheory.SpinCIndex.ProLocalNativeCoefficientConsumer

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

/-- The native-chart expression of the retained actual original recursion. -/
def localPositiveNativeCoefficient (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)
    (p : d.centerDomain) (a : positiveSpinors) (k : ℕ) (y : M) : C.positiveCore.Fiber y :=
  bundleHeatCoefficientInCoordinates g A.positiveCovariantDerivative K
    (localFamilyChart d p) (localFamilyChart d p).symm
    (fun v => paramDensity g (localFamilyChart d p) v / paramDensity g (localFamilyChart d p) 0)
    (fun y => (realUnitaryCoframe (V := C.positiveCore.Fiber) (F := positiveSpinors) (localPositiveFrame d p) y).symm.toContinuousLinearEquiv) a k y

/-- Native coefficients are smooth on the exact retained target in every order. -/
theorem localPositiveNativeCoefficient_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (p : d.centerDomain) (a : positiveSpinors) (k : ℕ) :
    ContMDiffOn I (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun y => (⟨y, localPositiveNativeCoefficient d K p a k y⟩ :
        TotalSpace positiveSpinors C.positiveCore.Fiber)) (localFamilyChart d p).target := by
  obtain ⟨hqi, hq, _, _⟩ := localPositiveFrame_chart_data d p
  have hstar : StarConvex ℝ 0 (localFamilyChart d p).source := by
    rw [localFamilyChart_source]; exact d.source_star
  obtain ⟨_, hJpos, hJdiff, _, _⟩ :=
    normalizedChartDensity_regular g (localFamilyChart d p) (localFamilyChart_center d p).2
  exact contMDiffOn_bundleHeatCoefficientInChart g A.positiveCovariantDerivative hcov hK
    (localFamilyChart d p) hstar hJdiff.contMDiffOn hJpos
    (fun y => (localPositiveFrame d p y).toContinuousLinearEquiv.restrictScalars ℝ) hq hqi a k

/-- The native coefficient equals the actual family coefficient on the exact
chart target. The inverse comparison is local; arbitrary extensions stay irrelevant. -/
theorem localPositiveNativeCoefficient_eq
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (p : d.centerDomain) (a : positiveSpinors) (k : ℕ) {y : M}
    (hy : y ∈ (localFamilyChart d p).target) :
    localPositiveNativeCoefficient d K p a k y =
      bundleHeatCoefficientInCoordinates g A.positiveCovariantDerivative K
        (framedSlice g hEnorm q B p)
        (fun z => (framedBranchInverse g hEnorm q B ((p : M), z)).2)
        (fun v => framedDensity g hEnorm q B ((p : M), v))
        (fun z => (localPositiveFrame d p z).symm.toContinuousLinearEquiv.restrictScalars ℝ) a k y := by
  have hstar : StarConvex ℝ 0 (localFamilyChart d p).source := by
    rw [localFamilyChart_source]; exact d.source_star
  apply transportCoefficient_congrOn g A.positiveCovariantDerivative hcov K
    (localFamilyChart d p) (framedSlice g hEnorm q B p)
    (localFamilyChart d p).symm (fun z => (framedBranchInverse g hEnorm q B ((p : M), z)).2)
    (fun v => paramDensity g (localFamilyChart d p) v / paramDensity g (localFamilyChart d p) 0)
    (fun v => framedDensity g hEnorm q B ((p : M), v))
    (fun z => (realUnitaryCoframe (V := C.positiveCore.Fiber) (F := positiveSpinors) (localPositiveFrame d p) z).symm.toContinuousLinearEquiv)
    (fun z => (localPositiveFrame d p z).symm.toContinuousLinearEquiv.restrictScalars ℝ) a
    (localFamilyChart d p).open_target hstar
    (localFamilyChart d p).mapsTo (localFamilyChart d p).mapsTo_symm
    (fun _ _ => rfl) (fun _ hz => localFamilyChart_inverse d p hz)
    (fun _ _ => rfl) (fun _ _ => rfl) k ?_ y hy
  intro m _
  exact (localPositiveNativeCoefficient_smooth d hcov hK p a m).of_le (by simp)

/-- Multiplying by the SAME cutoff gives a global equality to the actual
coefficient already used in P_N; no global agreement of uncut extensions is needed. -/
theorem localPositiveNativeCoefficient_cutoff_eq
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (p : d.centerDomain) (a : positiveSpinors) (k : ℕ) (y : M) :
    d.cutoff (p, y) • localPositiveNativeCoefficient d K p a k y =
      localPositiveCutoffCoefficient d K (fun _ => a) k p y := by
  by_cases hχ : d.cutoff (p, y) = 0
  · simp only [localPositiveCutoffCoefficient, hχ, zero_smul]
  · have hy : y ∈ (localFamilyChart d p).target := by
      rw [localFamilyChart_target]
      exact d.cutoff_domain (subset_tsupport _ hχ)
    rw [localPositiveNativeCoefficient_eq d hcov hK p a k hy]
    rfl

#check @localPositiveNativeCoefficient
#print localPositiveNativeCoefficient
#print axioms localPositiveNativeCoefficient
#check @localPositiveNativeCoefficient_smooth
#print axioms localPositiveNativeCoefficient_smooth
#check @localPositiveNativeCoefficient_eq
#print axioms localPositiveNativeCoefficient_eq
#check @localPositiveNativeCoefficient_cutoff_eq
#print axioms localPositiveNativeCoefficient_cutoff_eq

/-- The native-chart expression of the retained actual original recursion. -/
def localNegativeNativeCoefficient (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)
    (p : d.centerDomain) (a : negativeSpinors) (k : ℕ) (y : M) : C.negativeCore.Fiber y :=
  bundleHeatCoefficientInCoordinates g A.negativeCovariantDerivative K
    (localFamilyChart d p) (localFamilyChart d p).symm
    (fun v => paramDensity g (localFamilyChart d p) v / paramDensity g (localFamilyChart d p) 0)
    (fun y => (realUnitaryCoframe (V := C.negativeCore.Fiber) (F := negativeSpinors) (localNegativeFrame d p) y).symm.toContinuousLinearEquiv) a k y

/-- Native coefficients are smooth on the exact retained target in every order. -/
theorem localNegativeNativeCoefficient_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (p : d.centerDomain) (a : negativeSpinors) (k : ℕ) :
    ContMDiffOn I (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun y => (⟨y, localNegativeNativeCoefficient d K p a k y⟩ :
        TotalSpace negativeSpinors C.negativeCore.Fiber)) (localFamilyChart d p).target := by
  obtain ⟨hqi, hq, _, _⟩ := localNegativeFrame_chart_data d p
  have hstar : StarConvex ℝ 0 (localFamilyChart d p).source := by
    rw [localFamilyChart_source]; exact d.source_star
  obtain ⟨_, hJpos, hJdiff, _, _⟩ :=
    normalizedChartDensity_regular g (localFamilyChart d p) (localFamilyChart_center d p).2
  exact contMDiffOn_bundleHeatCoefficientInChart g A.negativeCovariantDerivative hcov hK
    (localFamilyChart d p) hstar hJdiff.contMDiffOn hJpos
    (fun y => (localNegativeFrame d p y).toContinuousLinearEquiv.restrictScalars ℝ) hq hqi a k

/-- The native coefficient equals the actual family coefficient on the exact
chart target. The inverse comparison is local; arbitrary extensions stay irrelevant. -/
theorem localNegativeNativeCoefficient_eq
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (p : d.centerDomain) (a : negativeSpinors) (k : ℕ) {y : M}
    (hy : y ∈ (localFamilyChart d p).target) :
    localNegativeNativeCoefficient d K p a k y =
      bundleHeatCoefficientInCoordinates g A.negativeCovariantDerivative K
        (framedSlice g hEnorm q B p)
        (fun z => (framedBranchInverse g hEnorm q B ((p : M), z)).2)
        (fun v => framedDensity g hEnorm q B ((p : M), v))
        (fun z => (localNegativeFrame d p z).symm.toContinuousLinearEquiv.restrictScalars ℝ) a k y := by
  have hstar : StarConvex ℝ 0 (localFamilyChart d p).source := by
    rw [localFamilyChart_source]; exact d.source_star
  apply transportCoefficient_congrOn g A.negativeCovariantDerivative hcov K
    (localFamilyChart d p) (framedSlice g hEnorm q B p)
    (localFamilyChart d p).symm (fun z => (framedBranchInverse g hEnorm q B ((p : M), z)).2)
    (fun v => paramDensity g (localFamilyChart d p) v / paramDensity g (localFamilyChart d p) 0)
    (fun v => framedDensity g hEnorm q B ((p : M), v))
    (fun z => (realUnitaryCoframe (V := C.negativeCore.Fiber) (F := negativeSpinors) (localNegativeFrame d p) z).symm.toContinuousLinearEquiv)
    (fun z => (localNegativeFrame d p z).symm.toContinuousLinearEquiv.restrictScalars ℝ) a
    (localFamilyChart d p).open_target hstar
    (localFamilyChart d p).mapsTo (localFamilyChart d p).mapsTo_symm
    (fun _ _ => rfl) (fun _ hz => localFamilyChart_inverse d p hz)
    (fun _ _ => rfl) (fun _ _ => rfl) k ?_ y hy
  intro m _
  exact (localNegativeNativeCoefficient_smooth d hcov hK p a m).of_le (by simp)

/-- Multiplying by the SAME cutoff gives a global equality to the actual
coefficient already used in P_N; no global agreement of uncut extensions is needed. -/
theorem localNegativeNativeCoefficient_cutoff_eq
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (p : d.centerDomain) (a : negativeSpinors) (k : ℕ) (y : M) :
    d.cutoff (p, y) • localNegativeNativeCoefficient d K p a k y =
      localNegativeCutoffCoefficient d K (fun _ => a) k p y := by
  by_cases hχ : d.cutoff (p, y) = 0
  · simp only [localNegativeCutoffCoefficient, hχ, zero_smul]
  · have hy : y ∈ (localFamilyChart d p).target := by
      rw [localFamilyChart_target]
      exact d.cutoff_domain (subset_tsupport _ hχ)
    rw [localNegativeNativeCoefficient_eq d hcov hK p a k hy]
    rfl

#check @localNegativeNativeCoefficient
#print localNegativeNativeCoefficient
#print axioms localNegativeNativeCoefficient
#check @localNegativeNativeCoefficient_smooth
#print axioms localNegativeNativeCoefficient_smooth
#check @localNegativeNativeCoefficient_eq
#print axioms localNegativeNativeCoefficient_eq
#check @localNegativeNativeCoefficient_cutoff_eq
#print axioms localNegativeNativeCoefficient_cutoff_eq

end IndexTheory.SpinCIndex.ProLocalNativeCoefficientConsumer
