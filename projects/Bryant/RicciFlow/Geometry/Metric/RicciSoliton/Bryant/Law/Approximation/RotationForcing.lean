/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RotationGradient
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.ForcingBound
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RadialBracket
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.HarmonicStrain

/-! # Strict superlinear forcing of a normal-flow rotation, as in Law, Proposition 3.1 -/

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

/-- The weighted vector Laplacian of any smooth lift of an angular generator decays
with a strict gain over the critical inverse-potential rate, uniformly on the end. -/
theorem rotation_lift_forcing_strict (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) (A : E₄ →L[ℝ] E₄)
    (ha : ∀ v w, ⟪A v, w⟫_ℝ + ⟪v, A w⟫_ℝ = 0)
    (U : Vec) (hU : ∀ y : E₄, C.start + 2 ≤ ‖y‖ → C.chartField U y = A y) :
    ∃ B ≥ 0, ∃ t : ℝ, ∀ p, t ≤ f p → let Q := weightedVectorLaplacian g (-f) U p
      √(g.inner p Q Q) ≤ B * (f p)^(-(1 / 256 : ℝ)-1) := by
  let H := vectorStrainField g U
  have hH := vectorStrainField_realizes (g := g) U
  have horth (z : E₄) : ⟪z, A z⟫_ℝ = 0 := by linarith only [ha z z,real_inner_comm z (A z)]
  obtain ⟨K,hK,hG⟩ := C.rotation_lift_strain_gradient_strict hs he A ha U hU H hH
  obtain ⟨D,hD,hS⟩ := C.rotation_scalar_strict hs he C.compactTailBands A horth
  refine ⟨6*K+2*D,by positivity,C.tail_to_potential ?_⟩
  filter_upwards [hG,hS,(C.scalar_zero_of_leading he.scalar_leading).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),tendsto_comap.eventually_gt_atTop (C.start+2),
    tendsto_comap.eventually_ge_atTop (1:ℝ)] with x hG hS hSc hx hr
  let p := C.chart x
  let T := VectorField.mlieBracket I₄ U (gradG g (-f)) p
  let d := fderiv ℝ C.chartScalar x (A x)
  have hpot := C.potential_eq x ((C.source_iff x).mpr (by linarith only [hx]))
  have hSc' : C.chartScalar x < 1/2 := hSc
  have hv := C.mlieBracket_rotation_grad_neg_sq A U hU hx (by linarith only [hSc']) (horth x)
  have hbr : √(g.inner p T T) ≤ 2*|d| := by
    change g.inner p T T = d^2 / (1-C.chartScalar x) at hv
    rw [hv,Real.sqrt_div (sq_nonneg d),Real.sqrt_sq_eq_abs]
    have hden : 1/2 ≤ √(1-C.chartScalar x) := (Real.le_sqrt (by norm_num)
      (by linarith only [hSc'])).mpr (by nlinarith only [hSc'])
    apply (div_le_iff₀ (by linarith only [hden])).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hden (abs_nonneg d)]
  have hpow : ‖x‖^(-(97/64 : ℝ)) ≤ ‖x‖^(-(257/256 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hr (by norm_num)
  have hscalar := hS.trans (mul_le_mul_of_nonneg_left hpow hD)
  have hq := weightedVectorLaplacian_norm_le_strain_bracket hs.soliton U H hH p
  dsimp only
  rw [hpot,show -(1/256 : ℝ)-1 = -(257/256 : ℝ) by norm_num]
  apply hq.trans
  have hleft := mul_le_mul_of_nonneg_left hG (by norm_num : (0:ℝ) ≤ 6)
  have hright := hbr.trans (mul_le_mul_of_nonneg_left hscalar (by norm_num : (0:ℝ) ≤ 2))
  exact (add_le_add hleft hright).trans_eq (by ring)

end BryantBlueprint.NormalEndChart
