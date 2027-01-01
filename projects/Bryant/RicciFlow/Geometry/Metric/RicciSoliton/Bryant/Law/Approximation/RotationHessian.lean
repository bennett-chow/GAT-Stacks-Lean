/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.CoordinateHessian
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.PolarSecondJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RotationPullback

/-! # The second intrinsic derivative of the lifted rotation strain -/

noncomputable section
open Manifold Filter Set Topology
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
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
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2

/-- The $f^{-3/2}$ bound for the covariant Hessian, obtained by applying the
coordinate estimate before undoing the parabolic scaling. -/
theorem rotation_lift_strain_hessian (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) (A : E₄ →L[ℝ] E₄)
    (ha : ∀ v w, ⟪A v, w⟫_ℝ + ⟪v, A w⟫_ℝ = 0)
    (U : Vec) (hU : ∀ y : E₄, C.start + 2 ≤ ‖y‖ → C.chartField U y = A y)
    (H : Two) (hH : ∀ p a b, H p (vec2 (I := I₄) a b) = lieDerivMetric g U p a b) :
    ∃ K ≥ 0, ∀ᶠ x in comap (norm : E₄ → ℝ) atTop,
      covariantJetSize g H 2 (C.chart x) ≤ K / (‖x‖ * √‖x‖) := by
  obtain ⟨J,hJ,_,_,hmet⟩ := polarGramModel_unit_bounds C hs he
  obtain ⟨D,_,hjet⟩ := C.polarGramModel_unit_jets hs he 2
  obtain ⟨B,hB,hrot⟩ := C.polarRotationStrain_unit_jets hs he A ha 2
  obtain ⟨K,hK,hest⟩ := exists_covariant_hessian_bound J D hJ
  refine ⟨K*B,mul_nonneg hK hB.le,?_⟩
  filter_upwards [tendsto_comap.eventually (hmet.and (hjet.and hrot)),
    tendsto_comap.eventually_gt_atTop (C.start+2)] with x hc hx
  let R := ‖x‖
  let y := radialDirection x
  have hr : 0 < R := by linarith only [hx,C.start_pos]
  have hy : ‖y‖ = 1 := norm_radialDirection hr
  have hy₀ : y ≠ 0 := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  obtain ⟨hell,hD',hT'⟩ := hc
  have hheight : movingHeight R 0 (Real.log ‖y‖) = R := by simp [movingHeight,hy]
  let Φ := normalMovingChart C R 0 hr
  have hmap : Φ y = C.chart x := by
    rw [normalMovingChart_apply,logPolarMap_eq,hheight]
    rw [BryantBlueprint.radialDirection,hy,inv_one,one_smul,norm_smul_radialDirection hr]
  have htail : C.start + 2 < movingHeight R 0 (Real.log ‖y‖) := by
    rw [hheight]; exact hx
  have hstart : C.start < movingHeight R 0 (Real.log ‖y‖) := by linarith only [htail]
  let P := (nonempty_pullbackGerm Φ (scaleMetric R⁻¹ (inv_pos.mpr hr) g) (R⁻¹ • H)
    (isCompact_singleton (x := y)) (singleton_subset_iff.mpr (mem_normalMovingChart C hr hy₀
      hstart))).some
  have hp : y ∈ P.region := P.covers (mem_singleton _)
  let T := fun z => rotationStrainForm (polarGramModel C R 0) z A
  have horth (z : E₄) : ⟪z, A z⟫_ℝ = 0 := by linarith only [ha z z,real_inner_comm z (A z)]
  have hTg := C.rotation_lift_pullbackGerm A horth U hU H hH hr P hp hy₀ htail
  have hgg := P.euclideanGram_agrees C hr hp
  have hbound := hest P.metric P.tensor y T
    (rotationStrainForm_smoothAt (polarGramModel_smoothAt C hr hy₀ hstart) A) hTg
    (fun v => by rw [hgg.self_of_nhds]; exact (hell y hy).1 v)
    (fun j hj => by rw [(hgg.iteratedFDeriv ℝ j).self_of_nhds]; exact hD' y hy j hj)
    (B*R^(-(1/2 : ℝ))) (mul_pos hB (Real.rpow_pos_of_pos hr _)) (hT' y hy)
  have hnat := P.normSq_scaled_iterCov hr R⁻¹ 2 hp
  have hcoef : R^(2+2)*(R⁻¹)^2 = R^2 := by field_simp
  rw [hcoef,hmap] at hnat
  rw [hnat,Real.sqrt_mul (sq_nonneg R),Real.sqrt_sq hr.le,Real.rpow_neg hr.le,
    ← Real.sqrt_eq_rpow] at hbound
  apply (le_div_iff₀ (mul_pos hr (Real.sqrt_pos.mpr hr))).mpr
  change √(normSq0S g (C.chart x) 4 (iterCov g 2 H 2 (C.chart x))) * (R*√R) ≤ K*B
  have hmul := mul_le_mul_of_nonneg_right hbound (Real.sqrt_nonneg R)
  rw [mul_assoc K,mul_assoc B,inv_mul_cancel₀ (Real.sqrt_pos.mpr hr).ne',mul_one] at hmul
  convert hmul using 1
  ring

end BryantBlueprint.NormalEndChart
