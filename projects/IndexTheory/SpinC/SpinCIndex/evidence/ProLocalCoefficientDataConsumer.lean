import SpinCIndex.evidence.ProLocalFrameDataConsumer
import SpinCIndex.evidence.ProOpenCoefficientConsumer
import SpinCIndex.evidence.ProJointSmoothL2Consumer

/-! BOTH original chiral frame/jet families and a genuine smooth cutoff on
one actual framed exponential/density family. The same domain, radius, inverse
and original frames are retained. Original smooth connections stay explicit
upstream inputs; compact-cover assembly and uniform estimates remain open. -/

noncomputable section
open Bundle DifferentialGeometry Set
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
open IndexTheory.SpinCIndex.ProLocalFrameDataConsumer
open IndexTheory.SpinCIndex.ProOpenCoefficientConsumer
open IndexTheory.SpinCIndex.ProJointSmoothL2Consumer
open IndexTheory.Index.HermitianSectionL2
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Analysis.HeatEquation MeasureTheory
namespace IndexTheory.SpinCIndex.ProLocalCoefficientDataConsumer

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
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual positive recursive coefficient, multiplied by the cutoff
of ONE retained local package, in its ORIGINAL output fiber. -/
def localPositiveCutoffCoefficient (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y)
    (a : d.centerDomain → positiveSpinors) (k : ℕ) (p : d.centerDomain) (y : M) : C.positiveCore.Fiber y :=
  d.cutoff (p, y) • bundleHeatCoefficientInCoordinates g A.positiveCovariantDerivative K
    (framedSlice g hEnorm q B p)
    (fun y => (framedBranchInverse g hEnorm q B ((p : M), y)).2)
    (fun v => framedDensity g hEnorm q B ((p : M), v))
    (fun y => (localPositiveFrame d p y).symm.toContinuousLinearEquiv.restrictScalars ℝ) (a p) k y

/-- Original joint coefficient regularity is derived from this complete
package, with no new chart/frame/cutoff regularity or support premise. -/
theorem localPositiveCutoffCoefficient_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (a : d.centerDomain → positiveSpinors) (ha : ContMDiff I 𝓘(ℝ, positiveSpinors) ∞ a) (k : ℕ) :
    ContMDiff (I.prod I) (I.prod 𝓘(ℝ, positiveSpinors)) ∞
      (fun z : d.centerDomain × M =>
        (⟨z.2, localPositiveCutoffCoefficient d K a k z.1 z.2⟩ : TotalSpace positiveSpinors C.positiveCore.Fiber)) := by
  exact originalPositiveOpenCutoffCoefficient_smooth A g hcov hK d.centerDomain
    ⟨Metric.ball (0 : Model4) (4 * d.radius), Metric.isOpen_ball⟩ d.source_star d.outputDomain
    (fun p => framedSlice g hEnorm q B p)
    (fun p y => (framedBranchInverse g hEnorm q B (p, y)).2)
    (fun p v => framedDensity g hEnorm q B (p, v))
    d.forward_smooth d.density_smooth d.density_positive d.inverse d.inverse_smooth
    (fun z => (congrArg Prod.snd (d.inverse_eq z)).symm)
    (fun p v => (d.inverse_left (p, v)).choose)
    (fun p y => (localPositiveFrame d p y).toContinuousLinearEquiv)
    (localPositiveFrame_forward_smooth d) (localPositiveFrame_inverse_smooth d)
    a ha d.cutoff d.cutoff_smooth d.cutoff_domain k

/-- Every coefficient of this SAME package has its original smooth-L2 value
and original integral norm. Hilbert parameter differentiability is not asserted. -/
theorem localPositiveCutoffCoefficients_smoothL2 [CompactSpace M]
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.positiveCovariantDerivative ∞)
    {K : ∀ y, C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, positiveSpinors →L[ℝ] positiveSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (positiveSpinors →L[ℝ] positiveSpinors)
        (fun y => C.positiveCore.Fiber y →L[ℝ] C.positiveCore.Fiber y))))
    (a : d.centerDomain → positiveSpinors) (ha : ContMDiff I 𝓘(ℝ, positiveSpinors) ∞ a) :
    ∃ s : ℕ → d.centerDomain → PositiveSmoothL2 C g,
      (∀ k p y, toSection I (riemannianVolumeMeasure I M g) (s k p) y =
        localPositiveCutoffCoefficient d K a k p y) ∧
      ∀ k p, ‖positiveSmoothEmbedding C g (s k p)‖ ^ 2 =
        ∫ y, ‖localPositiveCutoffCoefficient d K a k p y‖ ^ 2 ∂riemannianVolumeMeasure I M g := by
  have h (k : ℕ) := originalPositiveJointSection_smoothL2 C g
    (localPositiveCutoffCoefficient d K a k) (localPositiveCutoffCoefficient_smooth d hcov hK a ha k)
  choose s hs hn using h
  exact ⟨s, hs, hn⟩

#check @localPositiveCutoffCoefficient
#print localPositiveCutoffCoefficient
#print axioms localPositiveCutoffCoefficient
#check @localPositiveCutoffCoefficient_smooth
#print axioms localPositiveCutoffCoefficient_smooth
#check @localPositiveCutoffCoefficients_smoothL2
#print axioms localPositiveCutoffCoefficients_smoothL2

/-- The actual negative recursive coefficient, multiplied by the cutoff
of ONE retained local package, in its ORIGINAL output fiber. -/
def localNegativeCutoffCoefficient (d : OriginalLocalSpinorData g hEnorm q B A i)
    (K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y)
    (a : d.centerDomain → negativeSpinors) (k : ℕ) (p : d.centerDomain) (y : M) : C.negativeCore.Fiber y :=
  d.cutoff (p, y) • bundleHeatCoefficientInCoordinates g A.negativeCovariantDerivative K
    (framedSlice g hEnorm q B p)
    (fun y => (framedBranchInverse g hEnorm q B ((p : M), y)).2)
    (fun v => framedDensity g hEnorm q B ((p : M), v))
    (fun y => (localNegativeFrame d p y).symm.toContinuousLinearEquiv.restrictScalars ℝ) (a p) k y

/-- Original joint coefficient regularity is derived from this complete
package, with no new chart/frame/cutoff regularity or support premise. -/
theorem localNegativeCutoffCoefficient_smooth
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (a : d.centerDomain → negativeSpinors) (ha : ContMDiff I 𝓘(ℝ, negativeSpinors) ∞ a) (k : ℕ) :
    ContMDiff (I.prod I) (I.prod 𝓘(ℝ, negativeSpinors)) ∞
      (fun z : d.centerDomain × M =>
        (⟨z.2, localNegativeCutoffCoefficient d K a k z.1 z.2⟩ : TotalSpace negativeSpinors C.negativeCore.Fiber)) := by
  exact originalNegativeOpenCutoffCoefficient_smooth A g hcov hK d.centerDomain
    ⟨Metric.ball (0 : Model4) (4 * d.radius), Metric.isOpen_ball⟩ d.source_star d.outputDomain
    (fun p => framedSlice g hEnorm q B p)
    (fun p y => (framedBranchInverse g hEnorm q B (p, y)).2)
    (fun p v => framedDensity g hEnorm q B (p, v))
    d.forward_smooth d.density_smooth d.density_positive d.inverse d.inverse_smooth
    (fun z => (congrArg Prod.snd (d.inverse_eq z)).symm)
    (fun p v => (d.inverse_left (p, v)).choose)
    (fun p y => (localNegativeFrame d p y).toContinuousLinearEquiv)
    (localNegativeFrame_forward_smooth d) (localNegativeFrame_inverse_smooth d)
    a ha d.cutoff d.cutoff_smooth d.cutoff_domain k

/-- Every coefficient of this SAME package has its original smooth-L2 value
and original integral norm. Hilbert parameter differentiability is not asserted. -/
theorem localNegativeCutoffCoefficients_smoothL2 [CompactSpace M]
    (d : OriginalLocalSpinorData g hEnorm q B A i)
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative A.negativeCovariantDerivative ∞)
    {K : ∀ y, C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y}
    (hK : ContMDiff I (I.prod 𝓘(ℝ, negativeSpinors →L[ℝ] negativeSpinors)) ∞
      (fun y => (⟨y, K y⟩ : TotalSpace (negativeSpinors →L[ℝ] negativeSpinors)
        (fun y => C.negativeCore.Fiber y →L[ℝ] C.negativeCore.Fiber y))))
    (a : d.centerDomain → negativeSpinors) (ha : ContMDiff I 𝓘(ℝ, negativeSpinors) ∞ a) :
    ∃ s : ℕ → d.centerDomain → NegativeSmoothL2 C g,
      (∀ k p y, toSection I (riemannianVolumeMeasure I M g) (s k p) y =
        localNegativeCutoffCoefficient d K a k p y) ∧
      ∀ k p, ‖negativeSmoothEmbedding C g (s k p)‖ ^ 2 =
        ∫ y, ‖localNegativeCutoffCoefficient d K a k p y‖ ^ 2 ∂riemannianVolumeMeasure I M g := by
  have h (k : ℕ) := originalNegativeJointSection_smoothL2 C g
    (localNegativeCutoffCoefficient d K a k) (localNegativeCutoffCoefficient_smooth d hcov hK a ha k)
  choose s hs hn using h
  exact ⟨s, hs, hn⟩

#check @localNegativeCutoffCoefficient
#print localNegativeCutoffCoefficient
#print axioms localNegativeCutoffCoefficient
#check @localNegativeCutoffCoefficient_smooth
#print axioms localNegativeCutoffCoefficient_smooth
#check @localNegativeCutoffCoefficients_smoothL2
#print axioms localNegativeCutoffCoefficients_smoothL2

end IndexTheory.SpinCIndex.ProLocalCoefficientDataConsumer
