/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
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

/-- For a uniformly bounded compact multiplier on the scalar band, the
Gaussian radial error has precisely the manuscript weight. The regularizer
costs epsilon times the actual Gaussian mass at that temperature. -/
theorem signed_compact_band_gaussian_error
    (hn : normalizedGradientRicciSoliton g f) (hLW : LiWangMomentStatement g f)
    {a : ℝ} (ha : 0 < a) (hfloor : ∀ x, a ≤ metricScalarAt g x)
    (m : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (hm : HasCompactSupport (m : M → ℝ))
    {T ε B : ℝ} (hT : 1 ≤ T) (hε : 0 ≤ ε)
    (hb : ∀ x, m x ≤ B) (hband : Function.support (m : M → ℝ) ⊆ {x | metricScalarAt g x ≤ 4}) :
    let μ := riemannianVolumeMeasure 𝓘(ℝ, E) M g
    let band := {x | metricScalarAt g x ≤ 4}
    let G := gaussianWeight (f : M → ℝ) T
    (∫ x, m x*(signedBandError (f x)+T⁻¹+ε)*G x ∂μ) ≤
      B*(∫ x in band, ((1+f x)^(-(1/2:ℝ))+T⁻¹)*G x ∂μ)+
        (B*(∫ x in band, G x ∂μ))*ε := by
  intro μ band G
  let e := fun x => signedBandError (f x)
  have hf := normalizedGradientRicciSoliton_potential_nonneg hn
  have hfpos (x : M) : 0 < 1+f x := by linarith only [hf x]
  have he : Continuous e := (Real.continuous_sqrt.comp
    (continuous_const.add f.contMDiff.continuous)).inv₀ (fun x => (Real.sqrt_pos.mpr (hfpos x)).ne')
  have hG : Continuous G := (gaussianSmoothWeight f T).contMDiff.continuous
  have hGi : Integrable G μ := by
    simpa only [pow_zero,one_mul] using
      integrable_potential_pow_gaussian_of_liWangMoment hn hLW ha hfloor 0 hT
  have ht := inv_nonneg.mpr (zero_le_one.trans hT)
  have he₀ (x : M) : 0 ≤ e x := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have he₁ (x : M) : e x ≤ 1 := (inv_le_one₀ (Real.sqrt_pos.mpr (hfpos x))).mpr
    (Real.one_le_sqrt.mpr (by linarith only [hf x]))
  have hEi : Integrable (fun x => (e x+T⁻¹)*G x) μ := by
    apply (hGi.const_mul (1+T⁻¹)).mono' ((he.add continuous_const).mul hG).aestronglyMeasurable
    filter_upwards [] with x
    change ‖(e x+T⁻¹)*G x‖ ≤ (1+T⁻¹)*G x
    have hg : 0 ≤ G x := (Real.exp_pos _).le
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (add_nonneg (he₀ x) ht) hg)]
    exact mul_le_mul_of_nonneg_right (by linarith only [he₁ x]) (Real.exp_pos _).le
  have hi := Continuous.integrable_of_hasCompactSupport_riemannianVolumeMeasure g
    ((m.contMDiff.continuous.mul ((he.add continuous_const).add continuous_const)).mul hG)
    (show HasCompactSupport (fun x => m x*(e x+T⁻¹+ε)*G x) from hm.mul_right.mul_right)
  have hzero (x : M) (hx : x ∉ band) : m x*(e x+T⁻¹+ε)*G x = 0 := by
    have hmx : m x = 0 := by_contra fun hh => hx (hband hh)
    rw [hmx,zero_mul,zero_mul]
  change (∫ x, m x*(e x+T⁻¹+ε)*G x ∂μ) ≤ _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hid (x : M) : (1+f x)^(-(1/2:ℝ)) = e x := by
    rw [Real.rpow_neg (hfpos x).le,← Real.sqrt_eq_rpow]
    rfl
  simp_rw [hid]
  calc _ ≤ ∫ x in band, (B*((e x+T⁻¹)*G x)+(B*ε)*G x) ∂μ := by
         apply integral_mono_ae hi.integrableOn
           ((hEi.const_mul B).add (hGi.const_mul (B*ε))).integrableOn
         filter_upwards [] with x
         change m x*(e x+T⁻¹+ε)*G x ≤ B*((e x+T⁻¹)*G x)+(B*ε)*G x
         have hh := mul_le_mul_of_nonneg_right (hb x)
           (mul_nonneg (add_nonneg (add_nonneg (he₀ x) ht) hε)
             (show 0 ≤ G x from (Real.exp_pos _).le))
         linarith only [hh]
       _ = _ := by
         rw [integral_add (hEi.const_mul B).integrableOn (hGi.const_mul (B*ε)).integrableOn,
           integral_const_mul,integral_const_mul]
         ring

end RicciFlow.VolumeDichotomy
