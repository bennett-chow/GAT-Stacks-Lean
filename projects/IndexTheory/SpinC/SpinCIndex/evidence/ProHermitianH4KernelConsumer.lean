import SpinCIndex.evidence.ProHermitianH4SummabilityConsumer
import SpinCIndex.evidence.ProCompletedKernelActionConsumer

/-! Finite-regularity Hermitian bundle kernel from the original H4 completion.
Convergence, trace and action are proved for the same squared-resolvent lift.
This layer does not assert joint smoothness or a local asymptotic expansion. -/

noncomputable section
open Bundle MeasureTheory Set
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open IndexTheory.Index HermitianSectionL2
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProHermitianH4KernelConsumer
open ProHermitianSobolevAliasesConsumer ProHermitianH4EvaluationConsumer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [CompactSpace M] [T2Space M]
  {F : Type*} [modelGroup : NormedAddCommGroup F] [modelInner : InnerProductSpace ℂ F]
  [modelReal : NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
  {V : M → Type*} [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℂ (V x)] [∀ x, Module ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
  [VectorBundle ℂ F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [UnitaryAtlas F V]

private local instance cached0 : MeasurableSpace M := borel M
private local instance cached1 : BorelSpace M := ⟨rfl⟩

variable (g : SmoothRiemannianMetric I M) {J : Type*} [Fintype J]
  (ρ : SmoothPartitionOfUnity J I M Set.univ) (a b : J → M)
  (ha : ∀ j, tsupport (ρ j) ⊆ (chartAt H (a j)).source)
  (hb : ∀ j, tsupport (ρ j) ⊆ (trivializationAt F V (b j)).baseSet)

private local instance volumeFinite : IsFiniteMeasure (riemannianVolumeMeasure I M g) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace g
private local instance volumeOpenPositive : (riemannianVolumeMeasure I M g).IsOpenPosMeasure :=
  riemannianVolumeMeasure_isOpenPosMeasure g

open ProHermitianH4NormConsumer

open ProCompletedSpectralModesConsumer ProCompletedKernelConsumer
open ProCompletedKernelActionConsumer

variable [FiniteDimensional ℝ F] [∀ x, FiniteDimensional ℂ (V x)]
  [∀ x, CompleteSpace (V x)]

/-- The completed original H4 representative evaluated in its original fiber. -/
def hermitianH4Mode {κ : Type*}
    (basis : HilbertBasis κ ℂ (L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g)))
    (rate : κ → ℝ)
    (Q : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g) →L[ℂ]
      SpaceH4 (F := F) (V := V) I g ρ a b ha hb) (j : κ) (x : M) : V x :=
  evaluationH4 (F := F) (V := V) I g ρ a b ha hb x
    (Q (((((rate j + 1) ^ 2 : ℝ)) : ℂ) • basis j))

/-- The actual two-fiber series from those same completed representatives. -/
def hermitianH4Kernel {κ : Type*}
    (basis : HilbertBasis κ ℂ (L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g)))
    (rate : κ → ℝ)
    (Q : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g) →L[ℂ]
      SpaceH4 (F := F) (V := V) I g ρ a b ha hb) (t : ℝ) (x y : M) : V y →L[ℂ] V x :=
  spectralSectionKernel (hermitianH4Mode I g ρ a b ha hb basis rate Q) rate t x y

variable (hd : Module.finrank ℝ E = 4) {κ : Type*}
  (basis : HilbertBasis κ ℂ (L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g)))
  (rate : κ → ℝ) (hrate : ∀ j, 0 ≤ rate j)
  (R : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g) →L[ℂ]
    L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g))
  (hR : ∀ j, R (basis j) = ((rate j + 1 : ℝ) : ℂ)⁻¹ • basis j)
  (Q : L2Space (F := F) (V := V) I (riemannianVolumeMeasure I M g) →L[ℂ]
    SpaceH4 (F := F) (V := V) I g ρ a b ha hb)
  (hQ : (inclusionH4 (F := F) (V := V) I g ρ a b ha hb).comp Q = R.comp R)
  (d : ℕ) (hdim : ∀ x, Module.finrank ℂ (V x) ≤ d)

omit [FiniteDimensional ℝ F] [∀ x, FiniteDimensional ℂ (V x)] in
private theorem mode_eq_completed :
    hermitianH4Mode I g ρ a b ha hb basis rate Q =
      fun j x => evaluationH4 I g ρ a b ha hb x
        (completedSpectralMode basis rate Q 2 j) := by
  funext j x
  simp only [hermitianH4Mode, completedSpectralMode, map_smul]

include hd hrate hR hQ hdim

/-- Absolute operator-norm convergence at every pair of original fibers. -/
theorem hermitianH4Kernel_converges (t : ℝ) (ht : 0 < t) (x y : M) :
    Summable (fun j => ‖Real.exp (-t * rate j) • InnerProductSpace.rankOne ℂ
      (hermitianH4Mode I g ρ a b ha hb basis rate Q j x)
      (hermitianH4Mode I g ρ a b ha hb basis rate Q j y)‖) ∧
    HasSum (fun j => Real.exp (-t * rate j) • InnerProductSpace.rankOne ℂ
      (hermitianH4Mode I g ρ a b ha hb basis rate Q j x)
      (hermitianH4Mode I g ρ a b ha hb basis rate Q j y))
      (hermitianH4Kernel I g ρ a b ha hb basis rate Q t x y) := by
  have hs := (ProHermitianH4SummabilityConsumer.hermitianH4_spectral_summability
    I g ρ a b ha hb hd basis rate hrate R hR Q hQ d hdim).2
  obtain ⟨A, hA, hEval⟩ := evaluationH4_uniform (F := F) (V := V) I g ρ a b ha hb hd
  simpa only [hermitianH4Kernel, mode_eq_completed, completedSpectralKernel] using
    completedSpectralKernel_hasSum basis rate hrate Q 2
    (evaluationH4 I g ρ a b ha hb) A hA hEval ht (hs (t / 2) (by positivity)) x y

/-- The same kernel has an integrable complex-trace real part and the exact
heat-weight trace integral; there is no extra realification factor. -/
theorem hermitianH4Kernel_trace (t : ℝ) (ht : 0 < t) :
    Integrable (fun x => (LinearMap.trace ℂ (V x)
      (hermitianH4Kernel I g ρ a b ha hb basis rate Q t x x).toLinearMap).re)
      (riemannianVolumeMeasure I M g) ∧
    (∫ x, (LinearMap.trace ℂ (V x)
      (hermitianH4Kernel I g ρ a b ha hb basis rate Q t x x).toLinearMap).re
        ∂riemannianVolumeMeasure I M g) = ∑' j, Real.exp (-t * rate j) := by
  have hs := (ProHermitianH4SummabilityConsumer.hermitianH4_spectral_summability
    I g ρ a b ha hb hd basis rate hrate R hR Q hQ d hdim).2
  obtain ⟨A, hA, hEval⟩ := evaluationH4_uniform (F := F) (V := V) I g ρ a b ha hb hd
  have hn := evaluationH4_integral_norm (F := F) (V := V) I g ρ a b ha hb hd
  simpa only [hermitianH4Kernel, mode_eq_completed, completedSpectralKernel] using
    completedSpectralKernel_integral_trace (riemannianVolumeMeasure I M g)
    basis rate hrate R hR (inclusionH4 I g ρ a b ha hb) Q 2
    (by simpa only [pow_two, ContinuousLinearMap.mul_def] using hQ)
    (evaluationH4 I g ρ a b ha hb) (fun w => (hn w).1) (fun w => (hn w).2)
    A hA hEval ht (hs (t / 2) (by positivity))

/-- Kernel integration on every original H4 input is the same lifted heat,
whose original L2 image is the original basis heat operator. -/
theorem hermitianH4Kernel_action (t : ℝ) (ht : 0 < t)
    (w : SpaceH4 (F := F) (V := V) I g ρ a b ha hb) (x : M) :
    Integrable (fun y => hermitianH4Kernel I g ρ a b ha hb basis rate Q t x y
      (evaluationH4 I g ρ a b ha hb y w)) (riemannianVolumeMeasure I M g) ∧
    evaluationH4 I g ρ a b ha hb x
      (resolventHeatLift basis rate hrate Q 2 t ht (inclusionH4 I g ρ a b ha hb w)) =
      ∫ y, hermitianH4Kernel I g ρ a b ha hb basis rate Q t x y
        (evaluationH4 I g ρ a b ha hb y w) ∂riemannianVolumeMeasure I M g := by
  have hs := (ProHermitianH4SummabilityConsumer.hermitianH4_spectral_summability
    I g ρ a b ha hb hd basis rate hrate R hR Q hQ d hdim).2
  obtain ⟨A, hA, hEval⟩ := evaluationH4_uniform (F := F) (V := V) I g ρ a b ha hb hd
  have hn := evaluationH4_integral_norm (F := F) (V := V) I g ρ a b ha hb hd
  simpa only [hermitianH4Kernel, mode_eq_completed, completedSpectralKernel] using
    completedSpectralKernel_integral_action (riemannianVolumeMeasure I M g)
    basis rate hrate R hR (inclusionH4 I g ρ a b ha hb)
    (inclusionH4_injective I g ρ a b ha hb) Q 2
    (by simpa only [pow_two, ContinuousLinearMap.mul_def] using hQ)
    (evaluationH4 I g ρ a b ha hb) (fun v => (hn v).1) (fun v => (hn v).2)
    A hA hEval ht (hs (t / 2) (by positivity)) w x

#check @hermitianH4Mode
#print axioms hermitianH4Mode
#print hermitianH4Mode
#check @hermitianH4Kernel
#print axioms hermitianH4Kernel
#print hermitianH4Kernel
#check @hermitianH4Kernel_converges
#print axioms hermitianH4Kernel_converges
#check @hermitianH4Kernel_trace
#print axioms hermitianH4Kernel_trace
#check @hermitianH4Kernel_action
#print axioms hermitianH4Kernel_action

end IndexTheory.SpinCIndex.ProHermitianH4KernelConsumer
