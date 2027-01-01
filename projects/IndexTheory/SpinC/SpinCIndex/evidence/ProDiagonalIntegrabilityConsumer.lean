import SpinCIndex.evidence.ProFiniteDiagonalFamilyConsumer
import Mathlib.Analysis.Normed.Group.Bounded

noncomputable section
open Bundle DifferentialGeometry Set MeasureTheory
open DifferentialGeometry.Integral.Measure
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
namespace IndexTheory.SpinCIndex.ProDiagonalIntegrabilityConsumer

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

/-- Any measurable original coefficient fields with the SAME local source
values on a supplied finite compact family have integrable real supertrace.
This applies to the fixed-cover selected fields without reselecting them or
using the later curvature formula. No positive-volume or nonempty premise. -/
theorem integrable_originalDiagonalCoefficient_of_local_values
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
    (k : ℕ)
    (Up : ∀ x : M, C.positiveCore.Fiber x →L[ℂ] C.positiveCore.Fiber x)
    (Un : ∀ x : M, C.negativeCore.Fiber x →L[ℂ] C.negativeCore.Fiber x)
    (hmeas : Measurable (fiberSupertrace Up Un))
    (hvalues : ∀ x : M, ∃ c ∈ centers, ∃ hx : x ∈ (data c).centerDomain,
      x ∈ closure (Vcenter c) ∧
      (∀ η, Up x η = localPositiveCutoffCoefficient (data c)
        (fun y => (Kp y).restrictScalars ℝ)
        (fun _ => positiveChartCoframe C (C.indexAt c) x η) k ⟨x, hx⟩ x) ∧
      (∀ η, Un x η = localNegativeCutoffCoefficient (data c)
        (fun y => (Kn y).restrictScalars ℝ)
        (fun _ => negativeChartCoframe C (C.indexAt c) x η) k ⟨x, hx⟩ x)) :
    Integrable (fiberSupertrace Up Un) (riemannianVolumeMeasure I M g) := by
  classical
  choose Wp hWp hzp htp hpp hppval using fun c =>
    exists_localPositiveDiagonalCoefficient_extension (data c) hcovp hKp
      (closure (Vcenter c)) (hV c).1
  choose Wn hWn hzn htn hpn hpnval using fun c =>
    exists_localNegativeDiagonalCoefficient_extension (data c) hcovn hKn
      (closure (Vcenter c)) (hV c).1
  have hbnd (c : M) : ∃ b : ℝ, ∀ x ∈ closure (Vcenter c),
      ‖fiberSupertrace (Wp c k) (Wn c k) x‖ ≤ b :=
    (hV c).2.exists_bound_of_continuousOn
      ((Complex.continuous_re.comp_continuousOn (htp c k)).sub
        (Complex.continuous_re.comp_continuousOn (htn c k)))
  choose b hb using hbnd
  apply Integrable.of_bound hmeas.aestronglyMeasurable (∑ c ∈ centers, max 0 (b c))
  apply Filter.Eventually.of_forall
  intro x
  obtain ⟨c, hc, hx, hxc, hvp, hvn⟩ := hvalues x
  have heqp : Up x = Wp c k x := by
    ext η
    exact (hvp η).trans (hWp c k ⟨x, hx⟩ η).symm
  have heqn : Un x = Wn c k x := by
    ext η
    exact (hvn η).trans (hWn c k ⟨x, hx⟩ η).symm
  have heq : fiberSupertrace Up Un x = fiberSupertrace (Wp c k) (Wn c k) x := by
    simp only [fiberSupertrace, heqp, heqn]
  rw [heq]
  exact (hb c x hxc).trans ((le_max_right 0 (b c)).trans
    (Finset.single_le_sum (fun c _ => le_max_left 0 (b c)) hc))

#check @integrable_originalDiagonalCoefficient_of_local_values
#print axioms integrable_originalDiagonalCoefficient_of_local_values

end IndexTheory.SpinCIndex.ProDiagonalIntegrabilityConsumer
