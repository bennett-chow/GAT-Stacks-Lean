import Continuation.DiracRawConnection.All

/-! Zero-dimensional raw sums and iteration on actual original smooth spinors. -/
noncomputable section
open Bundle Set IndexTheory.Index
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology

section ZeroDimension
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V]

/-- The literal definition includes the zero-dimensional empty sum without NeZero. -/
example (hE : Module.finrank ℝ E = 0) (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I F V) (ψ : ∀ y, V y) (x : M) :
    rawBundleConnLap g cov ψ x = 0 := by
  rw [rawBundleConnLap_def]
  apply Finset.sum_eq_zero
  intro i _
  exact False.elim (by simpa only [hE, Nat.not_lt_zero] using i.isLt)

end ZeroDimension

namespace Smoothability.SpinSpinCCompatibility
local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ
variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] (s : TangentSpinLift I M)
private local instance spinorAdd (x : M) : IsTopologicalAddGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (IsTopologicalAddGroup S)
private local instance spinorSMul (x : M) : ContinuousSMul ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (ContinuousSMul ℝ S)
private local instance spinorBundle : FiberBundle S s.spinorCore.Fiber := s.spinorSmoothAtlas
private local instance spinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance spinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

/-- A second literal raw iterate is smooth on the same original full-spinor bundle. -/
example (ψ : ContMDiffSection I S ∞ s.spinorCore.Fiber) :
    ContMDiff I (I.prod 𝓘(ℝ, S)) ∞
      (fun y => TotalSpace.mk' S y
        (rawBundleConnLap s.metric s.spinConnection
          (rawBundleConnLap s.metric s.spinConnection ψ) y)) :=
  contMDiff_originalRawConnectionLaplacian s
    (rawBundleConnLap s.metric s.spinConnection ψ)
    (contMDiff_originalRawConnectionLaplacian s ψ ψ.contMDiff)

/-- The actual second-order terms cancel to the original, independently defined curvature term. -/
example (ψ : ContMDiffSection I S ∞ s.spinorCore.Fiber) (x : M) :
    s.spinorDirac (s.spinorDirac ψ) x + rawBundleConnLap s.metric s.spinConnection ψ x =
      s.spinCurvatureEndomorphism x (ψ x) := by
  rw [originalDiracSquare_eq_neg_raw_add_curvature s ψ ψ.contMDiff x]
  abel

end Smoothability.SpinSpinCCompatibility
