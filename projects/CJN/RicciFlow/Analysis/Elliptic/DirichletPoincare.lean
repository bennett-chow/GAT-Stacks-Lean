/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.DirichletSpace
import RicciFlow.Geometry.Comparison.AnchoredPoincare

/-! Geometric positive zero regions supply actual Dirichlet test coercivity. -/
noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace InnerProductSpace
namespace RicciFlow.Analysis.Elliptic
open DifferentialGeometry
open Analysis.Parabolic.TensorSpectral Integral.L2 Integral.Measure
open Tensor0SBundle Geometry.Operator Geometry.Riemannian Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- An actual scalar energy inequality gives the canonical test bound. -/
theorem dirichlet_test_bound_of_scalar_energy [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (Ω : Set M) {CP : ℝ}
    (hP : ∀ {f : M → ℝ}, ContMDiff I 𝓘(ℝ, ℝ) ∞ f → HasCompactSupport f →
      Function.support f ⊆ Ω →
      (∫ x, f x ^ 2 ∂riemannianVolumeMeasure I M g) ≤ CP *
        ∫ x, g.inner x (gradFun g f x) (gradFun g f x) ∂riemannianVolumeMeasure I M g)
    (S : SmoothCcTensorH1 g 0 0) (hS : S ∈ smoothScalarTestsOn g Ω) :
    ‖S.toCcTensor‖ ^ 2 ≤ CP * ‖covGrad g 0 0 S.toCcTensor‖ ^ 2 := by
  have hcs : HasCompactSupport (TensorRSField.scalar0 S.toCcTensor.toSection) := by
    apply HasCompactSupport.of_support_subset_isCompact S.toCcTensor.hasCompactSupport
    intro x hx
    apply subset_tsupport S.toCcTensor.toFun
    rw [Function.mem_support] at hx ⊢
    intro hz
    apply hx
    unfold TensorRSField.scalar0 TensorRSField.rs0 Tensor0SField.toScalarField
    change (S.toCcTensor.toFun x) (ContinuousMultilinearMap.constOfIsEmpty ℝ
      (fun _ : Fin 0 => E) (1 : ℝ)) Fin.elim0 = 0
    rw [hz]
    rfl
  have hs : ‖S.toCcTensor‖ ^ 2 = ∫ x, (TensorRSField.scalar0 S.toCcTensor.toSection x) ^ 2
      ∂riemannianVolumeMeasure I M g := by
    rw [← real_inner_self_eq_norm_sq, SmoothCcTensor.inner_eq_integral_scalar0_mul]
    simp only [pow_two]
  rw [hs, scalar_covGrad_norm_sq_energy_noncompact]
  exact hP (TensorRSField.scalar0_smooth S.toCcTensor.toSection) hcs ((subset_tsupport _).trans hS)

omit [I.Boundaryless] in
/-- The explicit anchored Poincare factor is nonnegative. -/
theorem anchoredPoincareFactor_nonneg
    (g : SmoothRiemannianMetric I M) (o : M) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    (A : Set M) : 0 ≤ anchoredPoincareFactor g o q r A := by
  have h₁ := hyperbolicRadialVolume_pos hq hr (d := Module.finrank ℝ E - 1)
  have h₃ := hyperbolicRadialVolume_pos hq (by positivity : 0 < 3 * r)
    (d := Module.finrank ℝ E - 1)
  unfold anchoredPoincareFactor
  positivity

/-- A positive-volume region disjoint from the Dirichlet domain supplies its
actual test bound through the lower-Ricci Poincare theorem. -/
theorem dirichlet_test_bound_of_anchor
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    [T2Space (TangentBundle I M)] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {q r : ℝ} (hq : 0 ≤ q) (hr : 0 < r)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (3 * r))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    (A Ω : Set M) (hAm : MeasurableSet A) (hAB : A ⊆ riemannianBallOf g o r)
    (hA0 : 0 < (riemannianVolumeMeasure I M g).real A)
    (hΩB : Ω ⊆ riemannianBallOf g o r) (hdis : Disjoint Ω A)
    (S : SmoothCcTensorH1 g 0 0) (hS : S ∈ smoothScalarTestsOn g Ω) :
    ‖S.toCcTensor‖ ^ 2 ≤ anchoredPoincareFactor g o q r A *
      ‖covGrad g 0 0 S.toCcTensor‖ ^ 2 := by
  apply dirichlet_test_bound_of_scalar_energy g Ω ?_ S hS
  intro f hf hfc hfΩ
  apply anchored_test_energy_bound g hg hn o hq hr hRic A hAm hAB hA0 hf hfc
    (hfΩ.trans hΩB)
  intro x hx
  by_contra hne
  exact Set.disjoint_left.mp hdis (hfΩ hne) hx

end RicciFlow.Analysis.Elliptic
