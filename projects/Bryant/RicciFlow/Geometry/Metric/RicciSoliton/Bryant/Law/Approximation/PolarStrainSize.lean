/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.PolarRotationStrain
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.PolarShell
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.PolarStrainJets

/-! # Strict power control of the strain and its first spatial derivative on the parabolic scale -/

noncomputable section
open Set Filter Metric Topology Manifold
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open BryantBlueprint BryantLaw
namespace BryantBlueprint.NormalEndChart
local notation "E₄" => Euc 4
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M}
  {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- The actual rescaled strain gains strictly more than half a power, uniformly throughout
a full-dimensional fixed shell, including its axial direction. -/
theorem polarRotationStrain_strict (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) (hf : C.CompactTailBands)
    (A : E₄ →L[ℝ] E₄) (hA : ∀ a b, ⟪A a, b⟫_ℝ + ⟪a, A b⟫_ℝ = 0) :
    AngularPowerBound (fun R y => rotationStrainForm (polarGramModel C R 0) y A) (65/128) := by
  obtain ⟨B,hB,h⟩ := C.rotationStrainForm_strict hs he hf A hA
  obtain ⟨b,hb⟩ := eventually_atTop.mp (eventually_comap.mp h)
  let J := (2:ℝ)^(193/128 : ℝ)
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  refine ⟨1/2,by norm_num,100*B*J,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (16:ℝ),eventually_gt_atTop (2*C.start),
    eventually_ge_atTop (2*b)] with R hr₀ hr₁ hr₂ y hy
  have hr : 0 < R := by linarith only [hr₀]
  let s := movingHeight R 0 (Real.log ‖y‖)
  let x := logPolarMap R 0 y
  let L := fderiv ℝ (logPolarMap R 0) y
  obtain ⟨hy₀,hl,_,hn,hL⟩ := zeroTime_polar_shell hr₀ hy
  have hx : C.start < s := by linarith only [hl,hr₁]
  have ht := hb s (by linarith only [hl,hr₂]) x hn
  have horth (z : E₄) : ⟪z, A z⟫_ℝ = 0 := by linarith only [hA z z,real_inner_comm z (A z)]
  have hpow : ‖x‖^(-(193/128 : ℝ)) ≤ R^(-(193/128 : ℝ))*J := by
    rw [hn]
    apply (Real.rpow_le_rpow_of_nonpos (half_pos hr) hl (by norm_num)).trans_eq
    rw [Real.div_rpow hr.le (by norm_num),div_eq_mul_inv,← Real.rpow_neg (by norm_num),neg_neg]
  have hsize := ht.trans (mul_le_mul_of_nonneg_left hpow hB)
  have hshift : R^(-(193/128 : ℝ))*R = R^(-(65/128 : ℝ)) := by
    rw [← Real.rpow_add_one hr.ne']; norm_num
  have hcalc : R⁻¹*(B*(R^(-(193/128 : ℝ))*J)*(10*R)*(10*R)) =
      100*B*J*R^(-(65/128 : ℝ)) := by
    rw [← hshift]
    field_simp
    ring
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro v hv
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro w hw
  rw [C.polarGramModel_rotation hr A horth hy₀ hx,norm_mul,
    Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  have hvec (u : E₄) (hu : ‖u‖ = 1) : ‖L u‖ ≤ 10*R := by
    simpa only [hu,mul_one] using (L.le_opNorm u).trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg u))
  apply (mul_le_mul_of_nonneg_left ((rotationStrainForm C.gram x A).le_opNorm₂ (L v) (L w))
    (inv_nonneg.mpr hr.le)).trans
  rw [← hcalc]
  gcongr
  · exact hvec v hv
  · exact hvec w hw

/-- All ordinary derivatives obey every exponent strictly below the established zeroth rate. -/
theorem polarRotationStrain_jet_strict (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C) (A : E₄ →L[ℝ] E₄)
    (hA : ∀ a b, ⟪A a, b⟫_ℝ + ⟪a, A b⟫_ℝ = 0) {q : ℝ} (hq : q < 65 / 128) (j : ℕ) :
    AngularPowerBound (fun R => iteratedFDeriv ℝ j
      (fun y => rotationStrainForm (polarGramModel C R 0) y A)) q := by
  have hsm : AngularSmooth (fun R y => rotationStrainForm (polarGramModel C R 0) y A) := by
    refine ⟨1/2,by norm_num,?_⟩
    filter_upwards [eventually_ge_atTop (16:ℝ),eventually_gt_atTop (2*C.start)] with R hr hs y hy
    obtain ⟨hy₀,hl,_⟩ := zeroTime_polar_shell hr hy
    exact rotationStrainForm_smoothAt (polarGramModel_smoothAt C (by linarith only [hr]) hy₀
      (by linarith only [hs,hl])) A
  exact AngularPowerBound.iteratedFDeriv_of_boundedJets j (by norm_num) hq
    (C.polarRotationStrain_strict hs he C.compactTailBands A hA) hsm
    (C.polarRotationStrain_boundedJets hs he A)

/-- Full ordinary derivative of the rescaled strain, after interpolation with its bounded jets. -/
theorem polarRotationStrain_gradient_strict (hs : PositiveSolitonChart g f)
    (he : IntrinsicSphericalEndEstimates C)
    (A : E₄ →L[ℝ] E₄) (hA : ∀ a b, ⟪A a, b⟫_ℝ + ⟪a, A b⟫_ℝ = 0) :
    AngularPowerBound (fun R => fderiv ℝ (fun y => rotationStrainForm (polarGramModel C R 0) y A))
      (129/256) := by
  obtain ⟨d,hd,B,hB,h⟩ := C.polarRotationStrain_jet_strict hs he A hA
    (by norm_num : (129/256 : ℝ) < 65/128) 1
  refine ⟨d,hd,B,hB,?_⟩
  filter_upwards [h] with R hR y hy
  simpa only [norm_iteratedFDeriv_one] using hR y hy

end BryantBlueprint.NormalEndChart
