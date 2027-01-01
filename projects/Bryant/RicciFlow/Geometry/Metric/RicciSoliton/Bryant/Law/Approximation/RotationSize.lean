/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.SharpCartesianStrain
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Fields.HarmonicStrain

/-! # The half-power initial strain estimate of the actual rotation lift -/

noncomputable section
open Manifold Filter Set Topology
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.DeTurck DifferentialGeometry.Integral.DivergenceTheorem
open BryantBlueprint BryantLaw
namespace BryantBlueprint.NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)
local notation "Vec" => Cₛ^∞⟮I₄; E₄, (TangentSpace I₄ : M → Type _)⟯

/-- The squared norm of the initial Lie strain is bounded by a constant divided by
the potential, uniformly on each high level. -/
theorem rotation_lift_strain_half_power (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) (A : E₄ →L[ℝ] E₄)
    (ha : ∀ v w, ⟪A v, w⟫_ℝ + ⟪v, A w⟫_ℝ = 0)
    (U : Vec) (hU : ∀ y : E₄, C.start + 2 ≤ ‖y‖ → C.chartField U y = A y) :
    ∃ B ≥ 0, ∃ t : ℝ, ∀ x, t ≤ f x → tensorSquare g (vectorStrainField g U) x ≤ B / f x := by
  obtain ⟨K,hK,h⟩ := C.rotationStrainForm_strict hs he C.compactTailBands A ha
  refine ⟨16*K^2,by positivity,C.tail_to_potential ?_⟩
  have hE := he.uniform_round.inverse_ellipticity C (C.scalar_zero_of_leading he.scalar_leading)
  filter_upwards [h,hE,tendsto_comap.eventually_gt_atTop (C.start+2),
    tendsto_comap.eventually_ge_atTop (1:ℝ)] with x hx hG hL hr
  let R := ‖x‖
  let p := C.chart x
  let H := vectorStrainField g U
  have hpos : 0 < R := by linarith only [hr]
  have hxc := (C.source_iff x).mpr (by linarith only [hL] : C.start < ‖x‖)
  have hpot := C.potential_eq x hxc
  let b := smoothOrthoFrameBasis g p
  have hb (i j) : g.inner p (b i) (b j) = if i = j then 1 else 0 := by
    simpa only [b,smoothOrthoFrameBasis_apply] using smoothOrthoFrame_orthonormal_at_center g p i j
  let F := (C.chart.isLocalDiffeomorphAt I₄ I₄ ∞ hxc).mfderivToContinuousLinearEquiv (by simp)
  let v (i : Fin (Module.finrank ℝ E₄)) : E₄ := F.symm (b i)
  have hv (i) : mfderiv I₄ I₄ C.chart x (v i) = b i := F.apply_symm_apply (b i)
  have hn (i) : ‖v i‖ ≤ √R := by
    have he := hG (v i)
    have hu : C.gram x (v i) (v i) = 1 := by
      change g.inner p (mfderiv I₄ I₄ C.chart x (v i)) (mfderiv I₄ I₄ C.chart x (v i)) = 1
      simp only [hv,hb,ite_true]
    rw [hu,mul_one] at he
    exact (Real.le_sqrt (norm_nonneg _) hpos.le).mpr he
  let Q := K / √R
  have hQ : 0 ≤ Q := div_nonneg hK (Real.sqrt_nonneg _)
  have hcomp (i j) : |H p (vec2 (I := I₄) (b i) (b j))| ≤ Q := by
    rw [vectorStrainField_realizes,← hv i,← hv j,C.lieDerivMetric_rotation_lift A U hU hL]
    rw [← Real.norm_eq_abs]
    apply ((rotationStrainForm C.gram x A).le_opNorm₂ _ _).trans
    have hm := mul_le_mul (mul_le_mul hx (hn i) (norm_nonneg _)
      (mul_nonneg hK (Real.rpow_nonneg (norm_nonneg x) _))) (hn j)
      (norm_nonneg _) (by positivity : 0 ≤ K*‖x‖^(-(193/128 : ℝ))*√R)
    apply hm.trans
    rw [mul_assoc _ (√R) (√R),Real.mul_self_sqrt hpos.le]
    have hshift : R^(-(193/128 : ℝ))*R = R^(-(65/128 : ℝ)) := by
      rw [← Real.rpow_add_one hpos.ne']; norm_num
    change K * R^(-(193/128 : ℝ)) * R ≤ K/√R
    rw [mul_assoc,hshift,Real.sqrt_eq_rpow,div_eq_mul_inv K,← Real.rpow_neg hpos.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr (by norm_num)) hK
  have hn' := normSq0S_le_card_of_component_bound g p 2 b
    (metricInverseInBasis_of_orthonormal g b hb) (H p) Q hQ (fun slots => ?_)
  · have hcard : Fintype.card (Fin 2 → Fin (Module.finrank ℝ E₄)) = 16 := by
      norm_num [Fintype.card_fun,Euc]
    rw [hcard] at hn'
    change normSq0S g p 2 (H p) ≤ 16*K^2 / f (C.chart x)
    rw [hpot]
    apply hn'.trans_eq
    dsimp only [Q]; rw [div_pow,Real.sq_sqrt hpos.le]; ring
  · rw [component0S_apply]
    have heq : (fun i : Fin 2 => b (slots i)) = vec2 (I := I₄) (b (slots 0)) (b (slots 1)) :=
      funext fun i => by fin_cases i <;> rfl
    rw [heq]; exact hcomp _ _

end BryantBlueprint.NormalEndChart
