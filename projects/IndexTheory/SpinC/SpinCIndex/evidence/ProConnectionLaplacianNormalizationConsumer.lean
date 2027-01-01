import IndexTheory.Index.SpinCBundleConnectionLaplacian4
import DifferentialGeometry.Geometry.Connection.Laplacian.VectorBundleTrace

/-! Compare the original intrinsic negative Hessian trace with the raw
connection Laplacian used by the Air local heat formulas. This is a sign and
operator-identification adapter, not a Weitzenbock theorem. -/

noncomputable section
open Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open IndexTheory.Index IndexTheory.Index.Spin4
open IndexTheory.Index.Spin4.BundleConnectionLaplacian4
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProConnectionLaplacianNormalizationConsumer

section General
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V]

/-- The same covariant Hessian gives opposite signs in Pro's intrinsic
connection Laplacian and Air's raw connection Laplacian. No global frame or
boundaryless, compactness, index or curvature hypothesis is used. -/
theorem negativeMetricTrace_hessian_eq_neg_rawBundleConnLap
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    {s : ∀ x, V x} {x : M}
    (hDs : MDifferentiableAt I (I.prod 𝓘(ℝ, E →L[ℝ] F))
      (fun y => (⟨y, cov s y⟩ : TotalSpace (E →L[ℝ] F)
        (fun y => TangentSpace I y →L[ℝ] V y))) x) :
    Helpers.negativeMetricTrace g (cov.hessian (LeviCivita g) s x) =
      -rawBundleConnLap g cov s x := by
  classical
  let b := stdOrthonormalBasis ℝ E
  let q := defaultMetricTangentCoframe g x
  have he (i j : Fin (Module.finrank ℝ E)) :
      g.inner x ((q.toContinuousLinearEquiv g).symm (b i))
        ((q.toContinuousLinearEquiv g).symm (b j)) = if i = j then 1 else 0 := by
    rw [MetricTangentCoframe.inner_symm_continuousLinearEquiv]
    exact (orthonormal_iff_ite.mp b.orthonormal) i j
  rw [Helpers.negativeMetricTrace_eq g b q,
    rawBundleConnLap_eq_sum_hessian_of_orthonormal g cov hDs
      (fun i => (q.toContinuousLinearEquiv g).symm (b i)) he]

end General

section Spinors
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {ι : Type*} {C : SpinCCocycle4 I M ι}
  (A : SpinCConnectionForms4 C) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x, MetricTangentCoframe g x) (R : SpinCFrameRegularity4 A g q)

include q R in
/-- Positive intrinsic/raw Laplacian identification on the original smooth
spinor, with precisely the original connection and Levi-Civita Hessian. -/
theorem positiveConnectionLaplacian_eq_neg_raw
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) (x : M) :
    positiveConnectionLaplacian A g s x =
      -rawBundleConnLap g A.positiveCovariantDerivative s x := by
  exact negativeMetricTrace_hessian_eq_neg_rawBundleConnLap g A.positiveCovariantDerivative
    ((BundleConnectionSmooth4.contMDiff_positiveCovariantDerivative A g q R
      s.contMDiff).mdifferentiableAt (by simp))

include q R in
/-- Negative intrinsic/raw Laplacian identification in the same conventions. -/
theorem negativeConnectionLaplacian_eq_neg_raw
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) (x : M) :
    negativeConnectionLaplacian A g s x =
      -rawBundleConnLap g A.negativeCovariantDerivative s x := by
  exact negativeMetricTrace_hessian_eq_neg_rawBundleConnLap g A.negativeCovariantDerivative
    ((BundleConnectionSmooth4.contMDiff_negativeCovariantDerivative A g q R
      s.contMDiff).mdifferentiableAt (by simp))

/-- An intrinsic positive square gives exactly the raw-operator convention
required by the local heat construction. The intrinsic square and potential
are explicit inputs; this adapter does not assert a Weitzenbock producer. -/
theorem positiveSmoothSquare_eq_neg_raw_of_intrinsic
    (hm : MatchesMetricCoframes (C := C) g q)
    (K : ∀ x, C.positiveCore.Fiber x →L[ℝ] C.positiveCore.Fiber x)
    (hSquare : ∀ s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber, ∀ x,
      bundleDiracMinus A g q (bundleDiracPlus A g q s) x =
        positiveConnectionLaplacian A g s x + K x (s x))
    (s : ContMDiffSection I positiveSpinors ∞ C.positiveCore.Fiber) (x : M) :
    smoothBundleDiracMinus A g q hm R (smoothBundleDiracPlus A g q hm R s) x =
      -(rawBundleConnLap g A.positiveCovariantDerivative s x - K x (s x)) := by
  change bundleDiracMinus A g q (bundleDiracPlus A g q s) x = _
  rw [hSquare, positiveConnectionLaplacian_eq_neg_raw A g q R]
  abel

/-- The corresponding negative square uses the same sign convention and the
original opposite chiral operators, with no realification or grading change. -/
theorem negativeSmoothSquare_eq_neg_raw_of_intrinsic
    (hm : MatchesMetricCoframes (C := C) g q)
    (K : ∀ x, C.negativeCore.Fiber x →L[ℝ] C.negativeCore.Fiber x)
    (hSquare : ∀ s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber, ∀ x,
      bundleDiracPlus A g q (bundleDiracMinus A g q s) x =
        negativeConnectionLaplacian A g s x + K x (s x))
    (s : ContMDiffSection I negativeSpinors ∞ C.negativeCore.Fiber) (x : M) :
    smoothBundleDiracPlus A g q hm R (smoothBundleDiracMinus A g q hm R s) x =
      -(rawBundleConnLap g A.negativeCovariantDerivative s x - K x (s x)) := by
  change bundleDiracPlus A g q (bundleDiracMinus A g q s) x = _
  rw [hSquare, negativeConnectionLaplacian_eq_neg_raw A g q R]
  abel

end Spinors

#check @negativeMetricTrace_hessian_eq_neg_rawBundleConnLap
#print axioms negativeMetricTrace_hessian_eq_neg_rawBundleConnLap
#check @positiveConnectionLaplacian_eq_neg_raw
#print axioms positiveConnectionLaplacian_eq_neg_raw
#check @negativeConnectionLaplacian_eq_neg_raw
#print axioms negativeConnectionLaplacian_eq_neg_raw

#check @positiveSmoothSquare_eq_neg_raw_of_intrinsic
#print axioms positiveSmoothSquare_eq_neg_raw_of_intrinsic
#check @negativeSmoothSquare_eq_neg_raw_of_intrinsic
#print axioms negativeSmoothSquare_eq_neg_raw_of_intrinsic

end IndexTheory.SpinCIndex.ProConnectionLaplacianNormalizationConsumer
