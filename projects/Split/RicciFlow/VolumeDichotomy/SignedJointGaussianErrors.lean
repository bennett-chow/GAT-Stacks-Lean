/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SignedCompactGaussianError
import RicciFlow.VolumeDichotomy.SignedJointDivergenceAtlas
import RicciFlow.VolumeDichotomy.SignedAxialExteriorAtlasData
import RicciFlow.VolumeDichotomy.SignedAxialGlobalOriginal

import RicciFlow.VolumeDichotomy.ScalarTailMoments

/-! # Original-shrinker constants for compact signed-ray on a spectral patch -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Filter Set MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open scoped Manifold ContDiff Topology Matrix BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The Gaussian ray error and the residual error on a compact test have one
temperature-independent coefficient. The regularizer multiplies the actual band
mass at the chosen temperature. The coefficient bound on the ray weight is
required only where the multiplier is nonzero. -/
theorem signed_joint_compact_gaussian_errors
    (hn : normalizedGradientRicciSoliton g f) (hLW : LiWangMomentStatement g f)
    {a : ℝ} (ha : 0 < a) (hfloor : ∀ x, a ≤ metricScalarAt g x)
    (m om : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (hm : HasCompactSupport (m : M → ℝ))
    (hm₀ : ∀ x, 0 ≤ m x) {T ε R C B W H : ℝ} (hT : 1 ≤ T) (hε : 0 ≤ ε)
    (hR : 0 ≤ R) (hC : 0 ≤ C) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (hbound : ∀ x, m x ≤ H) (hom : ∀ x ∈ Function.support (m : M → ℝ), |om x| ≤ W)
    (hband : Function.support (m : M → ℝ) ⊆ {x | metricScalarAt g x ≤ 4}) :
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
    let band := {x | metricScalarAt g x ≤ 4}
    let G := gaussianWeight (f : M → ℝ) T
    let D := B + W*(C+R)
    (∫ x, (m x*B*(signedBandError (f x)+ε) +
        |m x*om x| *(C*signedBandError (f x)+T⁻¹*R))*G x ∂μ) ≤
      (D*H)*(∫ x in band, ((1+f x)^(-(1/2:ℝ))+T⁻¹)*G x ∂μ)+
        ((D*H)*(∫ x in band, G x ∂μ))*ε := by
  intro μ band G D
  let e := fun x => signedBandError (f x)
  have hf := normalizedGradientRicciSoliton_potential_nonneg hn
  have he : Continuous e := (Real.continuous_sqrt.comp
    (continuous_const.add f.contMDiff.continuous)).inv₀ (fun x => (Real.sqrt_pos.mpr
      (show 0 < 1 + f x by linarith only [hf x])).ne')
  have hG : Continuous G := (gaussianSmoothWeight f T).contMDiff.continuous
  let L := fun x => (m x*B*(e x+ε)+|m x*om x| *(C*e x+T⁻¹*R))*G x
  let E₀ := fun x => m x*(e x+T⁻¹+ε)*G x
  have hcL : Continuous L := (((m.contMDiff.continuous.mul continuous_const).mul
    (he.add continuous_const)).add ((m.contMDiff.continuous.mul om.contMDiff.continuous).abs.mul
      ((continuous_const.mul he).add continuous_const))).mul hG
  have hsL : tsupport L ⊆ tsupport (m : M → ℝ) := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    apply subset_tsupport
    intro hzero
    exact hx (by simp [L,show m x = 0 from hzero])
  have hiL := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g hcL
    (hm.of_isClosed_subset (isClosed_tsupport _) hsL)
  have hiE := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    ((m.contMDiff.continuous.mul ((he.add continuous_const).add continuous_const)).mul hG)
    (show HasCompactSupport E₀ from hm.mul_right.mul_right)
  have hD : 0 ≤ D := add_nonneg hB (mul_nonneg hW (add_nonneg hC hR))
  have hmono : (∫ x, L x ∂μ) ≤ ∫ x, D*E₀ x ∂μ := by
    apply integral_mono hiL (hiE.const_mul D)
    intro x
    have he₀ : 0 ≤ e x := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have ht := inv_nonneg.mpr (zero_le_one.trans hT)
    have hG₀ : 0 ≤ G x := (Real.exp_pos _).le
    have hext := add_nonneg (mul_nonneg hC he₀) (mul_nonneg ht hR)
    have hwt : |m x*om x| ≤ m x*W := by
      by_cases hx : m x = 0
      · simp [hx]
      · rw [abs_mul,abs_of_nonneg (hm₀ x)]
        exact mul_le_mul_of_nonneg_left (hom x hx) (hm₀ x)
    have htail : C*e x+T⁻¹*R ≤ (C+R)*(e x+T⁻¹+ε) := by
      nlinarith only [mul_nonneg hC ht,mul_nonneg hR he₀,mul_nonneg (add_nonneg hC hR) hε]
    have hop := mul_le_mul_of_nonneg_left (show e x + ε ≤ e x + T⁻¹ + ε by linarith only [ht])
      (mul_nonneg (hm₀ x) hB)
    have hright := mul_le_mul hwt htail hext (mul_nonneg (hm₀ x) hW)
    change (m x*B*(e x+ε)+|m x*om x| * (C*e x+T⁻¹*R))*G x ≤
      (B+W*(C+R))*(m x*(e x+T⁻¹+ε)*G x)
    nlinarith only [mul_le_mul_of_nonneg_right (add_le_add hop hright) hG₀]
  rw [integral_const_mul] at hmono
  have hg := signed_compact_band_gaussian_error hn hLW ha hfloor m hm hT hε hbound hband
  exact hmono.trans ((mul_le_mul_of_nonneg_left hg hD).trans_eq (by ring))

end RicciFlow.VolumeDichotomy
