/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Neck.InwardIndex
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.Normalization
import DifferentialGeometry.Geometry.Comparison.Hessian.AlongGeodesic
import DifferentialGeometry.Geometry.Metric.Coordinates.InnerExpansion

/-!
# The inward length bound on an actual steady-soliton geodesic

Hamilton's identity controls the directional derivative of the potential.
The soliton equation supplies its second derivative along the geodesic, with
the sign `Ric = Hess f`. This leaves the geometric lower bound for the index
form of a minimizing segment with its initial point free on the level section.
-/

open Set Manifold
open scoped Manifold ContDiff Interval
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian.Geodesic
open DifferentialGeometry.Geometry.Riemannian.Variation
noncomputable section
namespace BryantBlueprint.SphericalEnd

local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T2Space M]

/-- The steady equation in the outward-potential convention, evaluated on a diagonal. -/
theorem outward_hessian_diagonal {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}
    (hsol : gradientRicciSoliton g (-f) 0) (x : M) (V : TangentSpace I₄ x) :
    hessFun g f x V V = ricciTensor g x V V := by
  have h := hsol x V V
  have he : ((-f : C^∞⟮I₄, M; ℝ⟯) : M → ℝ) = (-1 : ℝ) • (f : M → ℝ) := by
    funext y
    simp
  rw [he, hessFun_smul] at h
  change _ + (-1 : ℝ) * hessFun g f x V V = _ at h
  linarith

/-- The scalar first and second derivatives of the outward potential along an
actual unit geodesic, including the Hamilton gradient bound. -/
theorem directional_data_on_steady_segment (g : SmoothRiemannianMetric I₄ M)
    (f : C^∞⟮I₄, M; ℝ⟯)
    {B L : ℝ} (hB : 0 ≤ B)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ γ)
    (hgeo : ∀ t ∈ Icc 0 L, HasGeodesicEquationAt g γ t)
    (hunit : ∀ t ∈ Icc 0 L, g.inner (γ t) (curveVelocity γ t) (curveVelocity γ t) = 1)
    (hhess : ∀ t ∈ Icc 0 L, let V := curveVelocity γ t
      hessFun g f (γ t) V V = ricciTensor g (γ t) V V)
    (hgrad : ∀ t ∈ Icc 0 L, normGradSqFun g f (γ t) ≤ B ^ 2)
    : let ρ := fun t => ricciTensor g (γ t) (curveVelocity γ t) (curveVelocity γ t)
      (∀ t ∈ Icc 0 L, HasDerivAt (deriv (f ∘ γ)) (ρ t) t) ∧ ContinuousOn ρ (Icc 0 L) ∧
        ∀ t ∈ Icc 0 L, |deriv (f ∘ γ) t| ≤ B := by
  let ρ t := ricciTensor g (γ t) (curveVelocity γ t) (curveVelocity γ t)
  have hcomp : ContDiff ℝ ∞ (f ∘ γ) := contMDiff_iff_contDiff.mp (f.contMDiff.comp hγ)
  have hcomp₂ : ContDiff ℝ 2 (f ∘ γ) := hcomp.of_le (by norm_num)
  have hD (t : ℝ) (ht : t ∈ Icc 0 L) : deriv (deriv (f ∘ γ)) t = ρ t :=
    (deriv2_comp_geo_at g f.contMDiff hγ (hgeo t ht)).trans (hhess t ht)
  have hcs (t : ℝ) (ht : t ∈ Icc 0 L) : |deriv (f ∘ γ) t| ≤ B := by
    have hd := deriv_comp_eq_inner_grad_velocity g f.contMDiff hγ t
    change deriv (f ∘ γ) t = g.inner (γ t) (gradFun g f (γ t)) (curveVelocity γ t) at hd
    have h := abs_inner_le_sqrt_mul_sqrt g (γ t) (gradFun g f (γ t)) (curveVelocity γ t)
    change |g.inner (γ t) (gradFun g f (γ t)) (curveVelocity γ t)| ≤
      Real.sqrt (normGradSqFun g f (γ t)) *
      Real.sqrt (g.inner (γ t) (curveVelocity γ t) (curveVelocity γ t)) at h
    rw [← hd, hunit t ht, Real.sqrt_one, mul_one] at h
    exact h.trans ((Real.sqrt_le_iff).mpr ⟨hB,hgrad t ht⟩)
  refine ⟨?_, ?_, hcs⟩
  · exact fun t ht => (hcomp₂.differentiable_deriv_two t).hasDerivAt.congr_deriv (hD t ht)
  · apply (hcomp₂.continuous_iteratedDeriv' 2).continuousOn.congr
    intro t ht
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using (hD t ht).symm

/-- Directional identities from global Hamilton and steady equations. -/
theorem steady_directional_data (g : SmoothRiemannianMetric I₄ M)
    (f : C^∞⟮I₄, M; ℝ⟯) (hsol : gradientRicciSoliton g (-f) 0)
    {B L : ℝ} (hB : 0 ≤ B)
    (hE : ∀ x, hamiltonEnergy g f x = B ^ 2) (hR : ∀ x, 0 ≤ metricScalarAt g x)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ γ)
    (hgeo : ∀ t ∈ Icc 0 L, HasGeodesicEquationAt g γ t)
    (hunit : ∀ t ∈ Icc 0 L, g.inner (γ t) (curveVelocity γ t) (curveVelocity γ t) = 1)
    : let ρ := fun t => ricciTensor g (γ t) (curveVelocity γ t) (curveVelocity γ t)
      (∀ t ∈ Icc 0 L, HasDerivAt (deriv (f ∘ γ)) (ρ t) t) ∧ ContinuousOn ρ (Icc 0 L) ∧
        ∀ t ∈ Icc 0 L, |deriv (f ∘ γ) t| ≤ B := by
  apply directional_data_on_steady_segment g f hB hγ hgeo hunit
    (fun _ _ => outward_hessian_diagonal hsol _ _)
  intro t _
  have he := hE (γ t)
  change metricScalarAt g (γ t) + normGradSqFun g f (γ t) = _ at he
  linarith [hR (γ t)]

/-- The free-boundary index inequality along an actual inward unit speed geodesic
bounds its length using only the Hamilton constant, scalar sign and steady equation. -/
theorem steady_inward_index_length_bound (g : SmoothRiemannianMetric I₄ M)
    (f : C^∞⟮I₄, M; ℝ⟯) (hsol : gradientRicciSoliton g (-f) 0)
    {B L H v : ℝ} (hB : 0 ≤ B) (hL : 0 < L)
    (hE : ∀ x, hamiltonEnergy g f x = B ^ 2) (hR : ∀ x, 0 ≤ metricScalarAt g x)
    {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ, ℝ) I₄ ∞ γ)
    (hgeo : ∀ t ∈ Icc 0 L, HasGeodesicEquationAt g γ t)
    (hunit : ∀ t ∈ Icc 0 L, g.inner (γ t) (curveVelocity γ t) (curveVelocity γ t) = 1)
    (hinit : g.inner (γ 0) (gradFun g f (γ 0)) (curveVelocity γ 0) = -v)
    (hi : 0 ≤ -H + 3 / L - ∫ t in 0..L, (1 - t / L) ^ 2 *
      ricciTensor g (γ t) (curveVelocity γ t) (curveVelocity γ t)) :
    (H + v - B) * L ≤ 3 := by
  obtain ⟨hw, hc, hcs⟩ := steady_directional_data g f hsol hB hE hR hγ hgeo hunit
  exact inward_index_length_bound hL hw hc (fun t ht => (abs_le.mp (hcs t ht)).1)
    ((deriv_comp_eq_inner_grad_velocity g f.contMDiff hγ 0).trans hinit) hi

end BryantBlueprint.SphericalEnd
