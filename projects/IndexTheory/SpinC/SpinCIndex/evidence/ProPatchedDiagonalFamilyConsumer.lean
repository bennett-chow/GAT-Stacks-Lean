import SpinCIndex.evidence.ProFiniteDiagonalFamilyConsumer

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
namespace IndexTheory.SpinCIndex.ProPatchedDiagonalFamilyConsumer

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

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Patch BOTH original diagonal coefficient families with ONE least
containing index of the SAME compact cover. Every coefficient and finite-time
polynomial has measurable real complex supertrace. For each point one actual
local family, chosen BEFORE every order, time and chirality, fixes all original
source values. No smooth global frame or equality on overlaps is assumed. -/
theorem exists_patched_originalDiagonalCoefficient_fields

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
    (hcover : ∀ x, ∃ c ∈ centers, x ∈ closure (Vcenter c)) :
    ∃ Up : ℕ → ∀ x : M, C.positiveCore.Fiber x →L[ℂ] C.positiveCore.Fiber x,
      ∃ Un : ℕ → ∀ x : M, C.negativeCore.Fiber x →L[ℂ] C.negativeCore.Fiber x,
        (∀ k, Measurable (fiberSupertrace (Up k) (Un k))) ∧
        (∀ N t, Measurable (fiberSupertrace
          (fun x => ((4 * Real.pi * t) ^ 2)⁻¹ • ∑ k ∈ Finset.range (N + 1), t ^ k • Up k x)
          (fun x => ((4 * Real.pi * t) ^ 2)⁻¹ • ∑ k ∈ Finset.range (N + 1), t ^ k • Un k x))) ∧
        (∀ x : M, ∃ c ∈ centers, ∃ hx : x ∈ (data c).centerDomain,
          x ∈ closure (Vcenter c) ∧
          (∀ k,
            (∀ η, Up k x η = localPositiveCutoffCoefficient (data c)
              (fun y => (Kp y).restrictScalars ℝ)
              (fun _ => positiveChartCoframe C (C.indexAt c) x η) k ⟨x, hx⟩ x) ∧
            (∀ η, Un k x η = localNegativeCutoffCoefficient (data c)
              (fun y => (Kn y).restrictScalars ℝ)
              (fun _ => negativeChartCoframe C (C.indexAt c) x η) k ⟨x, hx⟩ x)) ∧
          (∀ N t,
            (∀ η, localPositiveParametrixTime (data c) (fun y => (Kp y).restrictScalars ℝ)
              N (⟨x, hx⟩, positiveChartCoframe C (C.indexAt c) x η) t x =
              (((4 * Real.pi * t) ^ 2)⁻¹ • ∑ k ∈ Finset.range (N + 1), t ^ k • Up k x) η) ∧
            (∀ η, localNegativeParametrixTime (data c) (fun y => (Kn y).restrictScalars ℝ)
              N (⟨x, hx⟩, negativeChartCoframe C (C.indexAt c) x η) t x =
              (((4 * Real.pi * t) ^ 2)⁻¹ • ∑ k ∈ Finset.range (N + 1), t ^ k • Un k x) η))) := by
  classical
  obtain ⟨Fp, Fn, htrace, hpolytrace, hcoeff, hpoly, _⟩ :=
    exists_finite_originalDiagonalCoefficient_fields g hEnorm A hcovp hKp hcovn hKn
      q branches data Vcenter centers (fun c => (hV c).1)
  let Kc : ℕ → Set M := finiteCoverSet centers (fun c => closure (Vcenter c))
  have hcovers : ∀ x, ∃ j, x ∈ Kc j := finiteCoverSet_covers centers _ hcover
  have hKc (j : ℕ) : MeasurableSet (Kc j) :=
    (finiteCoverSet_isCompact centers _ (fun c _ => (hV c).2) j).isClosed.measurableSet
  let Up (k : ℕ) (x : M) := coverPatch Kc hcovers (fun j => Fp j k) x
  let Un (k : ℕ) (x : M) := coverPatch Kc hcovers (fun j => Fn j k) x
  refine ⟨Up, Un, ?_, ?_, ?_⟩
  · intro k
    apply measurable_fiberSupertrace_coverPatch Kc hcovers hKc
    intro j
    exact (Complex.continuous_re.comp_continuousOn (htrace j k).1).sub
      (Complex.continuous_re.comp_continuousOn (htrace j k).2)
  · intro N t
    let Pp (j : ℕ) (x : M) : C.positiveCore.Fiber x →L[ℂ] C.positiveCore.Fiber x :=
      ((4 * Real.pi * t) ^ 2)⁻¹ • ∑ k ∈ Finset.range (N + 1), t ^ k • Fp j k x
    let Pn (j : ℕ) (x : M) : C.negativeCore.Fiber x →L[ℂ] C.negativeCore.Fiber x :=
      ((4 * Real.pi * t) ^ 2)⁻¹ • ∑ k ∈ Finset.range (N + 1), t ^ k • Fn j k x
    have hm := measurable_fiberSupertrace_coverPatch Kc hcovers hKc Pp Pn
      (fun j => (Complex.continuous_re.comp_continuousOn (hpolytrace j N t).1).sub
        (Complex.continuous_re.comp_continuousOn (hpolytrace j N t).2))
    convert hm using 1
    rfl
  · intro x
    let j := Nat.find (hcovers x)
    have hjmem : x ∈ Kc j := Nat.find_spec (hcovers x)
    cases hj : finiteCoverIndex centers j with
    | none =>
      have hempty : x ∈ (∅ : Set M) := by simpa only [Kc, finiteCoverSet, hj] using hjmem
      exact False.elim hempty
    | some c =>
      have hxc : x ∈ closure (Vcenter c) := by simpa only [Kc, finiteCoverSet, hj] using hjmem
      have hx : x ∈ (data c).centerDomain := (hV c).1 hxc
      refine ⟨c, c.property, hx, hxc, ?_, ?_⟩
      · intro k
        simpa only [Up, Un, coverPatch] using hcoeff j c hj k ⟨x, hx⟩
      · intro N t
        simpa only [Up, Un, coverPatch] using hpoly j c hj N t ⟨x, hx⟩

#check @exists_patched_originalDiagonalCoefficient_fields
#print axioms exists_patched_originalDiagonalCoefficient_fields

end IndexTheory.SpinCIndex.ProPatchedDiagonalFamilyConsumer
