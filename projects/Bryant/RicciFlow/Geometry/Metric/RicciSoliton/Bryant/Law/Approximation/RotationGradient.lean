/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.CoordinateGradient
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.PolarStrainSize
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.PolarUnitBounds
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.RotationPullback

/-! # Intrinsic first derivative of the global cutoff rotation strain -/

noncomputable section
open Manifold Filter Metric Set Topology
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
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
local notation "Two" => Tensor0SField (I := I₄) (M := M) ∞ 2

/-- The first covariant derivative of the true Lie strain is strictly smaller than the
inverse potential. The exponent includes the inverse square-root length rescaling. -/
theorem rotation_lift_strain_gradient_strict (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) (A : E₄ →L[ℝ] E₄)
    (ha : ∀ v w, ⟪A v, w⟫_ℝ + ⟪v, A w⟫_ℝ = 0)
    (U : Vec) (hU : ∀ y : E₄, C.start + 2 ≤ ‖y‖ → C.chartField U y = A y)
    (H : Two) (hH : ∀ p a b, H p (vec2 (I := I₄) a b) = lieDerivMetric g U p a b) :
    ∃ B ≥ 0, ∀ᶠ x in comap (norm : E₄ → ℝ) atTop,
      √(normSq0S g (C.chart x) 3 (metricNabla0S g H (C.chart x))) ≤ B*‖x‖^(-(257/256 : ℝ)) := by
  obtain ⟨J,hJ,D,hD,hmet⟩ := polarGramModel_unit_bounds C hs he
  obtain ⟨d,hd,B,hB,hg⟩ := C.polarRotationStrain_gradient_strict hs he A ha
  obtain ⟨s,hs',V,hV,hv⟩ := (C.polarRotationStrain_strict hs he C.compactTailBands A ha).mono
    (by norm_num : (129/256 : ℝ) ≤ 65/128)
  let K := 8*(√J)^3*(B+3*J*D*V)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [tendsto_comap.eventually (hmet.and (hg.and hv)),
    tendsto_comap.eventually_gt_atTop (C.start + 2)] with x hc hx
  let R := ‖x‖
  let y := radialDirection x
  have hr : 0 < R := by linarith only [hx,C.start_pos]
  have hy : ‖y‖ = 1 := norm_radialDirection hr
  have hy₀ : y ≠ 0 := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  obtain ⟨hmet',hG,hT⟩ := hc
  obtain ⟨hE,hDG⟩ := hmet' y hy
  have hDH := hG y (by simpa only [hy,sub_self,abs_zero] using hd)
  have hNH := hT y (by simpa only [hy,sub_self,abs_zero] using hs')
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
  have h_est := sqrt_normSq_covOne_of_coordinate P.metric P.tensor y T
    (rotationStrainForm_smoothAt (polarGramModel_smoothAt C hr hy₀ hstart) A) hTg hJ
    (fun v => by rw [hgg.self_of_nhds]; exact hE v)
  rw [hgg.fderiv_eq] at h_est
  let p := R^(-(129/256 : ℝ))
  have hscaled : √(normSq0S P.metric y 3 (iterCov P.metric 2 P.tensor 1 y)) ≤ K*p := by
    apply h_est.trans
    calc
      _ ≤ 8*(√J)^3*(B*p+3*J*D*(V*p)) := by
        gcongr
      _ = K*p := by dsimp only [K]; ring
  have h_natural := P.normSq_scaled_iterCov hr R⁻¹ 1 hp
  have hcoef : R^(2+1)* (R⁻¹)^2 = R := by field_simp
  rw [hcoef,hmap] at h_natural
  rw [h_natural,Real.sqrt_mul hr.le] at hscaled
  have hroot : √R * R^(-(257/256 : ℝ)) = p := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hr]; congr 1; norm_num
  apply (mul_le_mul_iff_right₀ (Real.sqrt_pos.mpr hr)).mp
  change √R * √(normSq0S g (C.chart x) 3 (iterCov g 2 H 1 (C.chart x))) ≤ √R*(K*_)
  rw [mul_left_comm,hroot]
  exact hscaled

end BryantBlueprint.NormalEndChart
