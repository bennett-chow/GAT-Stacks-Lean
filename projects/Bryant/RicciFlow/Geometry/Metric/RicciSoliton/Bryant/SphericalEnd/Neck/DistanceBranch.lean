/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.SteadyGeodesicIndex
import DifferentialGeometry.Geometry.Comparison.DistanceIndex

/-!
# Weighted distance comparison on a minimizing exponential branch

Apply Qin's arbitrary-weight index form comparison with the linear test
function `t/L`. In the convention Ric = Hess f the integral Ricci term is
bounded by the terminal directional derivative of f and its global Hamilton
gradient bound. This gives the precise upper bound needed at contact with a
compact level hypersurface. The branch theorem uses a complete smooth manifold
in the metric of the chosen Riemannian bundle.
-/

open Bundle Set Manifold MeasureTheory
open scoped Manifold ContDiff Interval Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
noncomputable section
namespace BryantBlueprint.SphericalEnd

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T2Space M] [SigmaCompactSpace M]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M ↦ TangentSpace I₄ x)] [PseudoEMetricSpace M]
  [IsRiemannianManifold I₄ M] [CompleteSpace M]
  [IsContinuousRiemannianBundle (Euc 4) (fun x : M ↦ TangentSpace I₄ x)]

/-- Along a unit minimizing segment, the distance branch satisfies the
four-dimensional steady drift Laplacian comparison with coefficient three. -/
theorem branch_laplacian_add_potential_deriv_le_on_segment (g : SmoothRiemannianMetric I₄ M)
    (hg : IsMetricNorm (I := I₄) (M := M) g) (f : C^∞⟮I₄, M; ℝ⟯)
    {B L : ℝ} (hB : 0 ≤ B) (hL : 0 < L)
    (p : M) (u : TangentSpace I₄ p) (hu : g.inner p u u = 1)
    (br : ExponentialInverseBranch g hg p)
    (hsrc : tangentSpaceModelContinuousLinearEquiv (I := I₄) p (L • u) ∈ br.hom.source)
    (hmin : ∀ η : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I₄ 1 η (Icc 0 L) → η 0 = p →
      η L = intrinsicGeodesic g hg p u L → arcLength g (intrinsicGeodesic g hg p u) 0 L ≤
        arcLength g η 0 L)
    (hhess : ∀ t ∈ Icc 0 L, let γ := intrinsicGeodesic g hg p u
      let V := curveVelocity γ t
      hessFun g f (γ t) V V = ricciTensor g (γ t) V V)
    (hgrad : ∀ t ∈ Icc 0 L, normGradSqFun g f (intrinsicGeodesic g hg p u t) ≤ B ^ 2) :
    let γ := intrinsicGeodesic g hg p u
    laplacian (LeviCivita g) g (branchRadius g br) (γ L) + deriv (f ∘ γ) L ≤ 3 / L + B := by
  let γ := intrinsicGeodesic g hg p u
  let ρ := fun t => ricciTensor g (γ t) (curveVelocity γ t) (curveVelocity γ t)
  have hγ := intrinsicGeodesic_contMDiff g hg p u
  have hgeo := intrinsicGeodesic_isGeodesic g hg p u
  have hv (t : ℝ) (_ : t ∈ Icc 0 L) : g.inner (γ t) (curveVelocity γ t) (curveVelocity γ t) = 1 :=
    (intrinsicGeodesic_speedSq_eq g hg p u t).trans hu
  obtain ⟨hw, hc, hcs⟩ := directional_data_on_steady_segment g f hB hγ
    (fun t _ => hgeo t) hv hhess hgrad
  have hweight := weighted_line_curvature_lower_at_endpoint hL hw hc
    (fun t ht => (abs_le.mp (hcs t ht)).2)
  have hi := branchLap_le_ricci_integral_of_minimizing g hg p u L hL hu br hsrc hmin
    (fun t : ℝ => t / L) (contDiff_id.div_const L) (zero_div _) (div_self hL.ne')
  change laplacian (LeviCivita g) g (branchRadius g br) (γ L) ≤
    ∫ t in 0..L, ((Module.finrank ℝ (Euc 4) - 1 : ℝ) * deriv (fun t : ℝ => t / L) t ^ 2 -
      (t / L) ^ 2 * ρ t) at hi
  have hd (t : ℝ) : deriv (fun s : ℝ => s / L) t = 1 / L := ((hasDerivAt_id t).div_const L).deriv
  have hd₄ : Module.finrank ℝ (Euc 4) = 4 := by simp
  simp only [hd, hd₄, Nat.cast_ofNat] at hi
  have hc' : ContinuousOn (fun t : ℝ => (t / L) ^ 2 * ρ t) (Icc 0 L) :=
    ((continuous_id.div_const L).pow 2).continuousOn.mul hc
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    (hc'.intervalIntegrable_of_Icc hL.le), intervalIntegral.integral_const] at hi
  change deriv (f ∘ γ) L - B ≤ ∫ t in 0..L, (t / L) ^ 2 * ρ t at hweight
  change laplacian (LeviCivita g) g (branchRadius g br) (γ L) + deriv (f ∘ γ) L ≤ 3 / L + B
  have hnum : (L - 0) • (((4 : ℝ) - 1) * (1 / L) ^ 2) = 3 / L := by
    simp only [smul_eq_mul, sub_zero]
    field_simp
    ring
  rw [hnum] at hi
  linarith

/-- The branch comparison for a globally steady metric. -/
theorem branch_laplacian_add_potential_deriv_le (g : SmoothRiemannianMetric I₄ M)
    (hg : IsMetricNorm (I := I₄) (M := M) g) (f : C^∞⟮I₄, M; ℝ⟯)
    (hsol : gradientRicciSoliton g (-f) 0) {B L : ℝ} (hB : 0 ≤ B) (hL : 0 < L)
    (hE : ∀ x, hamiltonEnergy g f x = B ^ 2) (hR : ∀ x, 0 ≤ metricScalarAt g x)
    (p : M) (u : TangentSpace I₄ p) (hu : g.inner p u u = 1)
    (br : ExponentialInverseBranch g hg p)
    (hsrc : tangentSpaceModelContinuousLinearEquiv (I := I₄) p (L • u) ∈ br.hom.source)
    (hmin : ∀ η : ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ) I₄ 1 η (Icc 0 L) → η 0 = p →
      η L = intrinsicGeodesic g hg p u L → arcLength g (intrinsicGeodesic g hg p u) 0 L ≤
        arcLength g η 0 L) :
    let γ := intrinsicGeodesic g hg p u
    laplacian (LeviCivita g) g (branchRadius g br) (γ L) + deriv (f ∘ γ) L ≤ 3 / L + B := by
  apply branch_laplacian_add_potential_deriv_le_on_segment g hg f hB hL p u hu br hsrc hmin
  · exact fun _ _ => outward_hessian_diagonal hsol _ _
  · intro t _
    have h := hE (intrinsicGeodesic g hg p u t)
    change metricScalarAt g _ + normGradSqFun g f _ = _ at h
    linarith [hR (intrinsicGeodesic g hg p u t)]

end BryantBlueprint.SphericalEnd
