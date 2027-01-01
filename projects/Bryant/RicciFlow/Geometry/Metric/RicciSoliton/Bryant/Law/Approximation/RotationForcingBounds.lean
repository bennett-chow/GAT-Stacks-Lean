/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.BracketDerivativeDecay
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.ForcingDerivative
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RotationFieldGradient
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RotationForcing
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RotationHessian
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RotationSize

/-! # The three geometric source estimates for Law's harmonic replacement

Z. Zhao and X. Zhu, *Rigidity of the Bryant Ricci soliton*, arXiv:2212.02889v2, §3,
and M. B. Law, *On steady and expanding Ricci solitons with asymptotic symmetries*,
arXiv:2505.20576v4, Proposition 3.1, construct drift-harmonic replacements of transported
angular generators. Here the source, differentiated source and strain estimates concern a
single global smooth lift and have a common high-potential threshold.
-/

noncomputable section
open Manifold Filter Set Topology
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.Integral.DivergenceTheorem
open BryantBlueprint BryantLaw
namespace BryantBlueprint.NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)
local notation "Vec" => Cₛ^∞⟮I₄; E₄, (TangentSpace I₄ : M → Type _)⟯

/-- Strict zeroth-order forcing decay, its first covariant derivative bound and the
initial half-power strain bound, derived from the spherical end. -/
theorem rotation_forcing_bounds (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) (K : E₄ →L[ℝ] E₄)
    (hK : ∀ v w, ⟪K v, w⟫_ℝ + ⟪v, K w⟫_ℝ = 0)
    (U : Vec) (hU : ∀ x : E₄, C.start + 2 ≤ ‖x‖ → C.chartField U x = K x) :
    ∃ t e B D J : ℝ, 0 < e ∧ 0 ≤ B ∧ 0 ≤ D ∧ 0 ≤ J ∧
      (∀ x, t ≤ f x → let q := weightedVectorLaplacian g (-f) U x
        √(g.inner x q q) ≤ B * (f x) ^ (-e - 1)) ∧
      (∀ x, t ≤ f x → let Q := weightedVectorLaplacianSection g (-f) U
        √(tensorSquare g (metricNabla0S g (metricDualOneForm g Q)) x) ≤ D / (f x * √(f x))) ∧
      ∀ x, t ≤ f x → tensorSquare g (vectorStrainField g U) x ≤ J / f x := by
  let H := vectorStrainField g U
  let T := lieBracketSection U (gradG g (-f))
  have hT x : T x = VectorField.mlieBracket I₄ U (gradG g (-f)) x := rfl
  have horth (z : E₄) : ⟪z, K z⟫_ℝ = 0 := by linarith only [hK z z,real_inner_comm z (K z)]
  obtain ⟨B,hB,t₁,h₁⟩ := C.rotation_lift_forcing_strict hs he K hK U hU
  obtain ⟨J,hJ,t₃,h₃⟩ := C.rotation_lift_strain_half_power hs he K hK U hU
  obtain ⟨D,hD,h₂⟩ := C.rotation_lift_strain_hessian hs he K hK U hU H
    (vectorStrainField_realizes (g := g) U)
  obtain ⟨L,hL,hbr⟩ := C.rotation_bracket_gradient_decay hs he K U hU horth
    (C.rotation_lift_field_gradient_bounded hs he K horth U hU)
  obtain ⟨t₂,h₂'⟩ : ∃ t : ℝ, ∀ x, t ≤ f x →
      √(tensorSquare g (metricNabla0S g (metricDualOneForm g
        (weightedVectorLaplacianSection g (-f) U))) x) ≤ (24*D+L)/(f x*√(f x)) := by
    apply C.tail_to_potential
    filter_upwards [h₂,hbr,C.eventually_source] with x hD' hbr' hx
    rw [C.potential_eq x hx]
    apply (weightedVector_derivative_le_strain_bracket hs.soliton U T hT H
      (vectorStrainField_realizes (g := g) U) _).trans
    apply (add_le_add (mul_le_mul_of_nonneg_left hD' (by norm_num : (0:ℝ) ≤ 24)) hbr').trans_eq
    ring
  let t := max (max t₁ t₂) t₃
  exact ⟨t,1/256,B,24*D+L,J,by norm_num,hB,by positivity,hJ,
    fun x hx => h₁ x (((le_max_left ..).trans (le_max_left ..)).trans hx),
    fun x hx => h₂' x (((le_max_right ..).trans (le_max_left ..)).trans hx),
    fun x hx => h₃ x ((le_max_right ..).trans hx)⟩

end BryantBlueprint.NormalEndChart
