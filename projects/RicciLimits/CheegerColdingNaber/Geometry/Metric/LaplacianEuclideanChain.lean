/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Metric.GradientEuclideanVectorChain
import CheegerColdingNaber.Geometry.Metric.GradientEuclideanChain
import CheegerColdingNaber.Geometry.Metric.DivergenceFiniteSum
import DifferentialGeometry.Geometry.Operator.Gradient.Regularity

/-! The actual Laplacian chain rule for smooth full Euclidean coordinate maps. -/
noncomputable section
namespace DifferentialGeometry
open Bundle Manifold Set Geometry.Operator
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- On an open smooth coordinate domain the actual Laplacian of a full
Euclidean-coordinate composition has the ordinary Hessian--Gram chain rule. -/
theorem laplacian_comp_euclidean_eq_sum
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M) {k : ℕ}
    (q : M → EuclideanSpace ℝ (Fin k)) {U : Set M} (hU : IsOpen U)
    (hq : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ q U)
    {ψ : EuclideanSpace ℝ (Fin k) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    {x : M} (hx : x ∈ U) :
    laplacian cov g (ψ ∘ q) x = ∑ α,
      (fderiv ℝ ψ (q x) (EuclideanSpace.single α 1) *
        laplacian cov g (fun y => q y α) x +
      ∑ β, fderiv ℝ (fun z => fderiv ℝ ψ z (EuclideanSpace.single α 1))
        (q x) (EuclideanSpace.single β 1) *
          g.inner x (gradFun g (fun y => q y β) x) (gradFun g (fun y => q y α) x)) := by
  classical
  let D (α : Fin k) (z : EuclideanSpace ℝ (Fin k)) :=
    fderiv ℝ ψ z (EuclideanSpace.single α 1)
  have hD (α : Fin k) : ContDiff ℝ ∞ (D α) :=
    (hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hqa : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞ q x :=
    hq.contMDiffAt (hU.mem_nhds hx)
  have hqc (α : Fin k) : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y => q y α) x :=
    (EuclideanSpace.proj α : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).contDiff.contMDiff
      |>.contMDiffAt.comp x hqa
  have hcoeff (α : Fin k) : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (D α ∘ q) x :=
    (hD α).contMDiff.contMDiffAt.comp x hqa
  let V (α : Fin k) (y : M) : TangentSpace I y :=
    D α (q y) • gradientFun g (fun z => q z α) y
  have hV (α : Fin k) : MDiffAt (T% (V α)) x :=
    ((hcoeff α).mdifferentiableAt (by simp)).smul_section
      ((gradientFun_contMDiffAt g (hqc α)).mdifferentiableAt (by simp))
  have hgrad : MDiffAt (T% fun y => gradientFun g (ψ ∘ q) y) x :=
    (gradientFun_contMDiffAt g (hψ.contMDiff.contMDiffAt.comp x hqa)).mdifferentiableAt (by simp)
  have hsum : MDiffAt (T% fun y => ∑ α, V α y) x :=
    MDifferentiableAt.sum_section (fun α _ => hV α)
  have heq : (fun y => gradientFun g (ψ ∘ q) y) =ᶠ[𝓝 x] (fun y => ∑ α, V α y) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact gradFun_comp_euclidean_eq_sum g q
      ((hq.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
      (hψ.differentiable (by simp) _)
  have hcov := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hgrad hsum Filter.univ_mem heq
  have hdiv : laplacian cov g (ψ ∘ q) x =
      divergence cov (fun y => ∑ α, V α y) x := by
    unfold laplacian divergence
    rw [hcov]
  rw [hdiv, divergence_finset_sum cov Finset.univ V (fun α _ => hV α)]
  apply Finset.sum_congr rfl
  intro α _
  change divergence cov ((D α ∘ q) • fun y => gradientFun g (fun z => q z α) y) x = _
  rw [divergence_smul_gradientFun_pair cov g
    ((hcoeff α).mdifferentiableAt (by simp))
    ((gradientFun_contMDiffAt g (hqc α)).mdifferentiableAt (by simp))]
  apply congrArg (fun z : ℝ => D α (q x) * laplacian cov g (fun y => q y α) x + z)
  change g.inner x (gradFun g (D α ∘ q) x) (gradFun g (fun y => q y α) x) = _
  rw [g.symm x, inner_gradFun_comp_euclidean_eq_sum g (fun y => q y α) q
    (hqa.mdifferentiableAt (by simp)) ((hD α).differentiable (by simp) _)]
  apply Finset.sum_congr rfl
  intro β _
  rw [g.symm x (gradFun g (fun y => q y α) x)]
end DifferentialGeometry
