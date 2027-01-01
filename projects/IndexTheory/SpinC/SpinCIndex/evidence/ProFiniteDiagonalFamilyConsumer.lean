import SpinCIndex.evidence.ProDiagonalExtensionConsumer
import SpinCIndex.evidence.ProFiniteCoverEnumerationConsumer
import SpinCIndex.evidence.ProFiniteLocalFamilyConsumer

noncomputable section
open Bundle DifferentialGeometry Set
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Connection
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.SpinCIndex.ProMetricCoframeFamilyConsumer
open IndexTheory.SpinCIndex.ProOriginalLocalFamilyConsumer
open IndexTheory.SpinCIndex.ProLocalFamilyDataConsumer
open IndexTheory.SpinCIndex.ProCocycleColumnConsumer
open IndexTheory.SpinCIndex.ProLocalCoefficientDataConsumer
open IndexTheory.SpinCIndex.ProLocalParametrixTimeConsumer
open IndexTheory.SpinCIndex.ProDiagonalExtensionConsumer
open IndexTheory.SpinCIndex.ProFiniteCoverEnumerationConsumer
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProFiniteDiagonalFamilyConsumer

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
  {ι : Type*} {C : SpinCCocycle4 I M ι} (A : SpinCConnectionForms4 C)

local instance : ∀ y, FiniteDimensional ℂ (C.positiveCore.Fiber y) :=
  fun y => VectorBundle.finiteDimensional ℂ positiveSpinors C.positiveCore.Fiber y
local instance : ∀ y, FiniteDimensional ℂ (C.negativeCore.Fiber y) :=
  fun y => VectorBundle.finiteDimensional ℂ negativeSpinors C.negativeCore.Fiber y

/-- Enumerate ONE supplied finite local family for BOTH actual chiral
coefficient fields. All orders and times use that same enumeration, with
ZERO unused maps and EMPTY unused sets. Original coefficient and parametrix
values remain fixed on every source vector; scalar traces are continuous
on the retained compact-center sets. -/
theorem exists_finite_originalDiagonalCoefficient_fields

    (hcovp : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {Kp : ∀ y, C.positiveCore.Fiber y →L[ℂ] C.positiveCore.Fiber y}
    (hKp : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, (Kp y).restrictScalars ℝ⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))

    (hcovn : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {Kn : ∀ y, C.negativeCore.Fiber y →L[ℂ] C.negativeCore.Fiber y}
    (hKn : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, (Kn y).restrictScalars ℝ⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (q : ι → ∀ p, MetricTangentCoframe g p)
    (branches : ∀ c : M, DiagonalInverseBranch g hEnorm c)
    (data : ∀ c : M, OriginalLocalSpinorData g hEnorm (q (C.indexAt c)) (branches c) A (C.indexAt c))
    (Vcenter : M → Set M) (centers : Finset M)
    (hV : ∀ c, closure (Vcenter c) ⊆ (data c).centerDomain) :
    ∃ Fp : ℕ → ℕ → ∀ x : M, C.positiveCore.Fiber x →L[ℂ] C.positiveCore.Fiber x,
      ∃ Fn : ℕ → ℕ → ∀ x : M, C.negativeCore.Fiber x →L[ℂ] C.negativeCore.Fiber x,
        (∀ j k, ContinuousOn (fun x => ContinuousLinearMap.finiteComplexTrace (F := C.positiveCore.Fiber x) (Fp j k x)) (finiteCoverSet centers (fun c => closure (Vcenter c)) j) ∧
          ContinuousOn (fun x => ContinuousLinearMap.finiteComplexTrace (F := C.negativeCore.Fiber x) (Fn j k x)) (finiteCoverSet centers (fun c => closure (Vcenter c)) j)) ∧
        (∀ j N t, ContinuousOn (fun x => ContinuousLinearMap.finiteComplexTrace
          (F := C.positiveCore.Fiber x) (((4 * Real.pi * t) ^ 2)⁻¹ • ∑ k ∈ Finset.range (N + 1), t ^ k • Fp j k x)) (finiteCoverSet centers (fun c => closure (Vcenter c)) j) ∧
          ContinuousOn (fun x => ContinuousLinearMap.finiteComplexTrace
          (F := C.negativeCore.Fiber x) (((4 * Real.pi * t) ^ 2)⁻¹ • ∑ k ∈ Finset.range (N + 1), t ^ k • Fn j k x)) (finiteCoverSet centers (fun c => closure (Vcenter c)) j)) ∧
        (∀ j (c : centers), finiteCoverIndex centers j = some c →
          ∀ k (p : (data c).centerDomain),
          (∀ η, Fp j k p η = localPositiveCutoffCoefficient (data c)
            (fun y => (Kp y).restrictScalars ℝ) (fun _ => positiveChartCoframe C (C.indexAt c) p η) k p p) ∧
          (∀ η, Fn j k p η = localNegativeCutoffCoefficient (data c)
            (fun y => (Kn y).restrictScalars ℝ) (fun _ => negativeChartCoframe C (C.indexAt c) p η) k p p)) ∧
        (∀ j (c : centers), finiteCoverIndex centers j = some c →
          ∀ N t (p : (data c).centerDomain),
          (∀ η, localPositiveParametrixTime (data c) (fun y => (Kp y).restrictScalars ℝ)
            N (p, positiveChartCoframe C (C.indexAt c) p η) t p =
            (((4 * Real.pi * t) ^ 2)⁻¹ • ∑ k ∈ Finset.range (N + 1), t ^ k • Fp j k p) η) ∧
          (∀ η, localNegativeParametrixTime (data c) (fun y => (Kn y).restrictScalars ℝ)
            N (p, negativeChartCoframe C (C.indexAt c) p η) t p =
            (((4 * Real.pi * t) ^ 2)⁻¹ • ∑ k ∈ Finset.range (N + 1), t ^ k • Fn j k p) η)) ∧
        (∀ j, finiteCoverIndex centers j = none → ∀ k x, Fp j k x = 0 ∧ Fn j k x = 0) := by
  classical
  choose Wp hWpv hWpz hWpt hWpp hWpval using fun c : M =>
    exists_localPositiveDiagonalCoefficient_extension (data c) hcovp hKp (closure (Vcenter c)) (hV c)
  choose Wn hWnv hWnz hWnt hWnp hWnval using fun c : M =>
    exists_localNegativeDiagonalCoefficient_extension (data c) hcovn hKn (closure (Vcenter c)) (hV c)
  let Fp (j k : ℕ) (x : M) : C.positiveCore.Fiber x →L[ℂ] C.positiveCore.Fiber x :=
    match finiteCoverIndex centers j with
    | some c => Wp c k x
    | none => 0
  let Fn (j k : ℕ) (x : M) : C.negativeCore.Fiber x →L[ℂ] C.negativeCore.Fiber x :=
    match finiteCoverIndex centers j with
    | some c => Wn c k x
    | none => 0
  refine ⟨Fp, Fn, ?_, ?_, ?_, ?_, ?_⟩
  · intro j k
    cases hj : finiteCoverIndex centers j with
    | none => simp only [finiteCoverSet, Fp, Fn, hj]; exact ⟨continuousOn_empty _, continuousOn_empty _⟩
    | some c => simpa only [finiteCoverSet, Fp, Fn, hj] using And.intro (hWpt c k) (hWnt c k)
  · intro j N t
    cases hj : finiteCoverIndex centers j with
    | none => simp only [finiteCoverSet, Fp, Fn, hj]; exact ⟨continuousOn_empty _, continuousOn_empty _⟩
    | some c => simpa only [finiteCoverSet, Fp, Fn, hj] using And.intro (hWpp c N t) (hWnp c N t)
  · intro j c hj k p
    constructor
    · intro η
      simpa only [Fp, hj] using hWpv c k p η
    · intro η
      simpa only [Fn, hj] using hWnv c k p η
  · intro j c hj N t p
    constructor
    · intro η
      simpa only [Fp, hj] using hWpval c N t p η
    · intro η
      simpa only [Fn, hj] using hWnval c N t p η
  · intro j hj k x
    simp only [Fp, Fn, hj, and_self]

#check @exists_finite_originalDiagonalCoefficient_fields
#print axioms exists_finite_originalDiagonalCoefficient_fields

end IndexTheory.SpinCIndex.ProFiniteDiagonalFamilyConsumer
