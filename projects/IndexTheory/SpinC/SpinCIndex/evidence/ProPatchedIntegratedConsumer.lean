import SpinCIndex.evidence.ProPatchedKernelBoundConsumer
import SpinCIndex.evidence.ProOriginalIntegratedErrorConsumer
import SpinCIndex.evidence.ProDiagonalIntegrabilityConsumer
import SpinCIndex.evidence.ProDiagonalPolynomialFieldConsumer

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
open IndexTheory.SpinCIndex.ProFiniteDiagonalFamilyConsumer
open IndexTheory.SpinCIndex.ProPatchedDiagonalFamilyConsumer
open IndexTheory.SpinCIndex.ProDiagonalPolynomialFieldConsumer
open IndexTheory.SpinCIndex.ProPatchedKernelBoundConsumer
open IndexTheory.SpinCIndex.ProOriginalIntegratedErrorConsumer
open IndexTheory.SpinCIndex.ProDiagonalIntegrabilityConsumer
open MeasureTheory Filter
open DifferentialGeometry.Integral.Measure
namespace IndexTheory.SpinCIndex.ProPatchedIntegratedConsumer

private abbrev Model4 := EuclideanSpace ℝ (Fin 4)
private local instance : NeZero (Module.finrank ℝ Model4) := ⟨by simp [Model4]⟩
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Model4 H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [CompactSpace M]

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

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- One fixed finite-cover choice yields integrable original coefficient
supertraces and an integrable uniform error with a vanishing original-volume
integral. The exact original coefficient values, both chiralities, all orders
and the common constant are retained. Local bounds/heat integrability here are
intermediate inputs supplied by the original energy consumer, not new primary
geometric axioms or a curvature formula. -/
theorem exists_patched_originalDiagonal_integrated_remainder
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
    (hV : ∀ c, closure (Vcenter c) ⊆ (data c).centerDomain ∧ IsCompact (closure (Vcenter c)))
    (hcover : ∀ x, ∃ c ∈ centers, x ∈ closure (Vcenter c))
    (Hp : ℝ → ∀ x y : M, C.positiveCore.Fiber y →L[ℂ] C.positiveCore.Fiber x)
    (Hn : ℝ → ∀ x y : M, C.negativeCore.Fiber y →L[ℂ] C.negativeCore.Fiber x)
    (hbound : ∃ Cb ≥ 0, (∀ c ∈ centers, ∀ p : (data c).centerDomain,
      (p : M) ∈ closure (Vcenter c) → ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ x,
      ∃ U : C.positiveCore.Fiber p →L[ℂ] C.positiveCore.Fiber x,
        (∀ η, U η = localPositiveParametrixTime (data c) (fun y => (Kp y).restrictScalars ℝ)
          2 (p, positiveChartCoframe C (C.indexAt c) p η) T x) ∧
        ‖Hp T x p - U‖ ≤ Cb * T) ∧ (∀ c ∈ centers, ∀ p : (data c).centerDomain,
      (p : M) ∈ closure (Vcenter c) → ∀ T : ℝ, 0 < T → T ≤ 1 → ∀ x,
      ∃ U : C.negativeCore.Fiber p →L[ℂ] C.negativeCore.Fiber x,
        (∀ η, U η = localNegativeParametrixTime (data c) (fun y => (Kn y).restrictScalars ℝ)
          2 (p, negativeChartCoframe C (C.indexAt c) p η) T x) ∧
        ‖Hn T x p - U‖ ≤ Cb * T))
    (hheat : ∀ t : ℝ, 0 < t → Integrable
      (fiberSupertrace (fun x => Hp t x x) (fun x => Hn t x x))
      (riemannianVolumeMeasure I M g)) :
    ∃ Up : ℕ → ∀ x : M, C.positiveCore.Fiber x →L[ℂ] C.positiveCore.Fiber x,
      ∃ Un : ℕ → ∀ x : M, C.negativeCore.Fiber x →L[ℂ] C.negativeCore.Fiber x,
        (∀ k, Measurable (fiberSupertrace (Ep := C.positiveCore.Fiber) (Em := C.negativeCore.Fiber) (Up k) (Un k))) ∧
        (∀ (N : ℕ) (t : ℝ), Measurable (fiberSupertrace (Ep := C.positiveCore.Fiber) (Em := C.negativeCore.Fiber)
          (diagonalHeatPolynomial4 Up N t)
          (diagonalHeatPolynomial4 Un N t))) ∧
        (∀ x : M, ∃ c ∈ centers, ∃ hx : x ∈ (data c).centerDomain,
          x ∈ closure (Vcenter c) ∧
          (∀ k,
            (∀ η, Up k x η = localPositiveCutoffCoefficient (data c)
              (fun y => (Kp y).restrictScalars ℝ)
              (fun _ => positiveChartCoframe C (C.indexAt c) x η) k ⟨x, hx⟩ x) ∧
            (∀ η, Un k x η = localNegativeCutoffCoefficient (data c)
              (fun y => (Kn y).restrictScalars ℝ)
              (fun _ => negativeChartCoframe C (C.indexAt c) x η) k ⟨x, hx⟩ x)) ∧
          (∀ (N : ℕ) (t : ℝ),
            (∀ η, localPositiveParametrixTime (data c) (fun y => (Kp y).restrictScalars ℝ)
              N (⟨x, hx⟩, positiveChartCoframe C (C.indexAt c) x η) t x =
              diagonalHeatPolynomial4 Up N t x η) ∧
            (∀ η, localNegativeParametrixTime (data c) (fun y => (Kn y).restrictScalars ℝ)
              N (⟨x, hx⟩, negativeChartCoframe C (C.indexAt c) x η) t x =
              diagonalHeatPolynomial4 Un N t x η))) ∧
        ∃ Cb ≥ 0, (∀ t : ℝ, 0 < t → t ≤ 1 → ∀ x : M,
          ‖Hp t x x - diagonalHeatPolynomial4 Up 2 t x‖ ≤ Cb * t ∧
          ‖Hn t x x - diagonalHeatPolynomial4 Un 2 t x‖ ≤ Cb * t) ∧
        (∀ k : ℕ, Integrable (fiberSupertrace (Up k) (Un k))
          (riemannianVolumeMeasure I M g)) ∧
        (∀ t : ℝ, 0 < t → t ≤ 1 →
          Integrable (fiberSupertrace
            (fun x => Hp t x x - diagonalHeatPolynomial4 Up 2 t x)
            (fun x => Hn t x x - diagonalHeatPolynomial4 Un 2 t x))
            (riemannianVolumeMeasure I M g) ∧
          |∫ x, fiberSupertrace
            (fun x => Hp t x x - diagonalHeatPolynomial4 Up 2 t x)
            (fun x => Hn t x x - diagonalHeatPolynomial4 Un 2 t x) x
            ∂riemannianVolumeMeasure I M g| ≤
            4 * (Cb * t) * (riemannianVolumeMeasure I M g).real univ) ∧
        Tendsto (fun t : ℝ => ∫ x, fiberSupertrace
          (fun x => Hp t x x - diagonalHeatPolynomial4 Up 2 t x)
          (fun x => Hn t x x - diagonalHeatPolynomial4 Un 2 t x) x
          ∂riemannianVolumeMeasure I M g) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨Up, Un, hm, hmp, hlocal, Cb, hCb, hb⟩ :=
    exists_patched_originalDiagonal_remainder_of_local_bounds
      (I := I) (C := C) (Kp := Kp) (Kn := Kn)
      g hEnorm A hcovp hKp hcovn hKn q branches data Vcenter centers hV hcover Hp Hn hbound
  have hi := original_diagonal_error_integrable_bound_and_limit g
    (fun t x => Hp t x x) (fun t x => Hn t x x) Up Un Cb hb hheat (fun t => hmp 2 t)
  refine ⟨Up, Un, hm, hmp, hlocal, Cb, hCb, hb, ?_, hi.1, hi.2⟩
  intro k
  apply integrable_originalDiagonalCoefficient_of_local_values
    g hEnorm A hcovp hKp hcovn hKn q branches data Vcenter centers hV k (Up k) (Un k) (hm k)
  intro x
  obtain ⟨c, hc, hx, hxc, hvalues, _⟩ := hlocal x
  exact ⟨c, hc, hx, hxc, (hvalues k).1, (hvalues k).2⟩

#check @exists_patched_originalDiagonal_integrated_remainder
#print axioms exists_patched_originalDiagonal_integrated_remainder

end IndexTheory.SpinCIndex.ProPatchedIntegratedConsumer
