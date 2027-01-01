/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Euclidean.LogSobolevCutoffs

/-! # Sharp Euclidean logarithmic Sobolev inequality for noncompact Lipschitz densities

The compact-test inequality of Peng Lu's Euclidean development is exhausted using radial
cutoffs. The three integrability hypotheses are with respect to ordinary Lebesgue measure.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology NNReal
namespace RicciFlow.Analysis.Euclidean
variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Sharp logarithmic Sobolev inequality for global Lipschitz tests with integrable
mass, Dirichlet energy and signed entropy. -/
theorem sharp_logSobolev_of_lipschitz_integrable {τ : ℝ} (hτ : 0 < τ)
    {f : E → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    (hm : Integrable (fun x => f x ^ 2))
    (henergy : Integrable (fun x => ‖gradient f x‖ ^ 2))
    (hentropy : Integrable (fun x => f x ^ 2 * Real.log (f x ^ 2))) :
    4 * τ * (∫ x, ‖gradient f x‖ ^ 2) - (∫ x, f x ^ 2 * Real.log (f x ^ 2)) +
        (∫ x, f x ^ 2) * Real.log (∫ x, f x ^ 2) ≥
      ((n : ℝ) + (n : ℝ) / 2 * Real.log (4 * Real.pi * τ)) * (∫ x, f x ^ 2) := by
  let c := fun R : ℕ => radialEntropyCutoff (n := n) R
  let v := fun R => c R * f
  have hl (R : ℕ) : LocallyLipschitz (v R) :=
    (show ContDiff ℝ 1 (fun z : ℝ × ℝ => z.1 * z.2) from
      contDiff_fst.mul contDiff_snd).locallyLipschitz.comp
        ((radialEntropyCutoff_lipschitz R).locallyLipschitz.prodMk hf.locallyLipschitz)
  have hev (x : E) : ∀ᶠ R in atTop, v R =ᶠ[𝓝 x] f := by
    filter_upwards [eventually_radialEntropyCutoff_one x] with R hR
    filter_upwards [hR] with y hy
    exact show c R y * f y = f y by rw [show c R y = 1 from hy,one_mul]
  have hmass : Tendsto (fun R => ∫ x, v R x ^ 2) atTop (𝓝 (∫ x, f x ^ 2)) := by
    apply tendsto_integral_of_dominated_convergence _
      (fun R => ((hl R).continuous.pow 2).aestronglyMeasurable) hm
    · intro R
      refine Eventually.of_forall fun x => ?_
      change ‖(c R x * f x)^2‖ ≤ f x^2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hc := radialEntropyCutoff_mem R x
      rw [mul_pow]
      apply mul_le_of_le_one_left (sq_nonneg _)
      nlinarith [hc.1,hc.2,mul_nonneg hc.1 (sub_nonneg.mpr hc.2)]
    · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [hev x] with R hR using congrArg (fun a : ℝ => a^2) hR.eq_of_nhds.symm
  have hent : Tendsto (fun R => ∫ x, v R x^2 * Real.log (v R x^2)) atTop
      (𝓝 (∫ x, f x^2 * Real.log (f x^2))) := by
    apply tendsto_integral_of_dominated_convergence _
      (fun R => (Real.continuous_mul_log.comp ((hl R).continuous.pow 2)).aestronglyMeasurable)
      (hentropy.abs.add hm)
    · intro R
      exact Eventually.of_forall fun x =>
        abs_cutoff_sq_mul_log_le (f x) _ (radialEntropyCutoff_mem R x)
    · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [hev x] with R hR using
        congrArg (fun a : ℝ => a^2 * Real.log (a^2)) hR.eq_of_nhds.symm
  have hi : Integrable (fun x => ‖fderiv ℝ f x‖^2) := by
    simpa only [gradient,LinearIsometryEquiv.norm_map] using henergy
  have hD : Tendsto (fun R => ∫ x, ‖fderiv ℝ (v R) x‖^2) atTop
      (𝓝 (∫ x, ‖fderiv ℝ f x‖^2)) := by
    apply tendsto_integral_of_dominated_convergence _
      (fun R => ((measurable_fderiv ℝ (v R)).norm.pow_const 2).aestronglyMeasurable)
      ((hi.add hm).const_mul 2)
    · intro R
      filter_upwards [hf.ae_differentiableAt (μ := volume),
        (radialEntropyCutoff_lipschitz (n := n) R).ae_differentiableAt (μ := volume)] with x hd hdc
      have hc := radialEntropyCutoff_mem R x
      have hd₁ : ‖fderiv ℝ (c R) x‖ ≤ 1 :=
        norm_fderiv_le_of_lipschitz ℝ (radialEntropyCutoff_lipschitz R)
      have hs : ‖fderiv ℝ (v R) x‖ ≤ ‖fderiv ℝ f x‖ + |f x| := by
        rw [show v R = c R * f from rfl,fderiv_mul hdc hd]
        apply (norm_add_le _ _).trans
        simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc.1] using
          add_le_add (mul_le_of_le_one_left (norm_nonneg (fderiv ℝ f x)) hc.2)
            (mul_le_of_le_one_right (abs_nonneg (f x)) hd₁)
      have ht := pow_le_pow_left₀ (norm_nonneg _) hs 2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      change ‖fderiv ℝ (v R) x‖ ^ 2 ≤ 2 * (‖fderiv ℝ f x‖ ^ 2 + f x ^ 2)
      nlinarith [ht,sq_abs (f x),sq_nonneg (‖fderiv ℝ f x‖ - |f x|)]
    · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [hev x] with R hR using
        congrArg (fun a => ‖a‖^2) (hR.fderiv_eq (𝕜 := ℝ)).symm
  have hDir : Tendsto (fun R => ∫ x, ‖gradient (v R) x‖^2) atTop
      (𝓝 (∫ x, ‖gradient f x‖^2)) := by
    simpa only [gradient,LinearIsometryEquiv.norm_map] using hD
  apply le_of_tendsto_of_tendsto (hmass.const_mul _)
    (((hDir.const_mul (4*τ)).sub hent).add
      (Real.continuous_mul_log.continuousAt.tendsto.comp hmass))
  exact Eventually.of_forall fun R =>
    sharp_logSobolev_of_locallyLipschitz hτ (hl R) (radialEntropyCutoff_compact R).mul_right

end RicciFlow.Analysis.Euclidean
