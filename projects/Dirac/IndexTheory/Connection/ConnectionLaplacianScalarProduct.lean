import IndexTheory.Connection.HessianScalarProduct
import DifferentialGeometry.Geometry.Connection.Laplacian.Trivial
import DifferentialGeometry.Geometry.Connection.ChartFrame.OrthonormalBasis
import Mathlib.Tactic.Module

/-! # The scalar product rule for the connection Laplacian -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem gradient_frame (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) :
    gradientFun g f x = ∑ i : Fin (Module.finrank ℝ E),
      mvfderiv I f x (smoothOrthoFrame g x i x) • smoothOrthoFrame g x i x := by
  classical
  let b := smoothOrthoFrameBasis g x
  have hc (i : Fin (Module.finrank ℝ E)) :
      b.repr (gradientFun g f x) i = mvfderiv I f x (b i) := by
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    have he := congrArg (fun v => g.inner x (b i) v) (b.sum_repr (gradientFun g f x))
    simp only [map_sum, map_smul, smul_eq_mul, b, smoothOrthoFrameBasis_apply,
      smoothOrthoFrame_orthonormal_at_center, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true] at he
    rw [g.symm, inner_gradientFun] at he
    simpa only [b, smoothOrthoFrameBasis_apply] using he
  simpa only [hc, b, smoothOrthoFrameBasis_apply] using (b.sum_repr (gradientFun g f x)).symm

variable [T2Space M] [I.Boundaryless]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

/-- The connection Laplacian obeys the product rule with the actual scalar
Laplacian and gradient. Both mixed Hessian terms contribute to the factor two. -/
theorem rawBundleConnLap_smul
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {f : M → ℝ} {σ : ∀ y, V y} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x)
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% σ) x) :
    rawBundleConnLap g cov (fun y => f y • σ y) x =
      f x • rawBundleConnLap g cov σ x +
      (2 : ℝ) • cov σ x (gradientFun g f x) +
      laplacian (LeviCivita g) g f x • σ x := by
  have hfS : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) 2 (T% f) x :=
    (contMDiffAt_section (F := ℝ) (E := Trivial M ℝ) x).mpr hf
  have hcross : (∑ i : Fin (Module.finrank ℝ E),
      mvfderiv I f x (smoothOrthoFrame g x i x) • cov σ x (smoothOrthoFrame g x i x)) =
        cov σ x (gradientFun g f x) := by
    rw [gradient_frame, map_sum]
    simp only [map_smul]
  erw [← rawBundleConnLap_trivial_eq_laplacian g hf,
    rawBundleConnLap_eq_sum_hessian_of_contMDiffAt g cov hc (hf.smul_section hσ),
    rawBundleConnLap_eq_sum_hessian_of_contMDiffAt g cov hc hσ,
    rawBundleConnLap_eq_sum_hessian_of_contMDiffAt g (CovariantDerivative.trivial I M ℝ)
      inferInstance hfS]
  change (∑ i : Fin (Module.finrank ℝ E), cov.hessian (LeviCivita g)
    (fun y => f y • σ y) x (smoothOrthoFrame g x i x) (smoothOrthoFrame g x i x)) = _
  simp_rw [cov.hessian_smul (LeviCivita g) hf hσ]
  simp only [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_smul]
  rw [hcross]
  module

end DifferentialGeometry.Geometry.Connection
