/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import ResolutionMomentInputs

/-! # Transferring a target moment without loss of exponent -/

noncomputable section

open Set Filter MeasureTheory Manifold ComplexManifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology

namespace MMPCheck.Projective

attribute [local instance] ComplexManifold.realIsManifold

open private comap_density from VolumePullback

/-- An upper bound on the pulled reference measure gives a pointwise
inequality almost everywhere. Integrate only p−1 powers against the
weighted measure to retain the full exponent p. -/
theorem open_moment : OpenMoment := by
  intro X Y _ _ V _ q hq W hW pos θ C hC bound f p hf pf hp int le
  let μ := V.withDensity (fun x => ENNReal.ofReal (W x))
  let ν := θ.withDensity (fun y => ENNReal.ofReal (f y))
  have hl : μ ≤ ν.comap q := by
    rw [← hq.comap_map μ]
    refine Measure.le_iff.mpr fun s hs => ?_
    rw [hq.comap_apply, hq.comap_apply]
    exact le _
  have hw : μ ≤ V.withDensity (ENNReal.ofReal C •
      (fun x => ENNReal.ofReal (f (q x)))) := by
    rw [withDensity_smul' _ _ ENNReal.ofReal_ne_top, ← withDensity_smul_measure]
    apply hl.trans
    unfold ν
    rw [comap_density hq]
    refine Measure.le_iff.mpr fun s hs => ?_
    rw [withDensity_apply _ hs, withDensity_apply _ hs]
    exact lintegral_mono' (Measure.restrict_mono_measure bound s) (le_refl _)
  have ae : (fun x => ENNReal.ofReal (W x)) ≤ᵐ[V]
      ENNReal.ofReal C • (fun x => ENNReal.ofReal (f (q x))) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hW.ennreal_ofReal
    intro s hs _
    have e := hw s
    unfold μ at e
    rwa [withDensity_apply _ hs, withDensity_apply _ hs] at e
  have split (x : ℝ) (hx : 0 ≤ x) : x * x ^ (p - 1) = x ^ p := by
    rw [← Real.rpow_one_add' hx (by linarith : 1 + (p - 1) ≠ 0),
      show 1 + (p - 1) = p by ring]
  have mom : Integrable (fun y => f y ^ (p - 1)) ν := by
    apply (integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal
      (ae_of_all θ fun _ => ENNReal.ofReal_lt_top)).mpr
    exact int.congr (ae_of_all _ fun y => by
      dsimp only
      rw [ENNReal.toReal_ofReal (pf y), smul_eq_mul, split _ (pf y)])
  have comp : Integrable (fun x => f (q x) ^ (p - 1)) μ :=
    (mom.mono_measure le).comp_measurable hq.measurable
  have major := (integrable_withDensity_iff_integrable_smul' hW.ennreal_ofReal
    (ae_of_all V fun _ => ENNReal.ofReal_lt_top)).mp (comp.const_mul (C ^ (p - 1)))
  apply (integrable_norm_rpow_iff hW.aestronglyMeasurable
    (ENNReal.ofReal_pos.mpr (zero_lt_one.trans hp)).ne' ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal (zero_lt_one.trans hp).le]
  refine major.mono' (hW.norm.pow_const p).aestronglyMeasurable ?_
  filter_upwards [ae] with x hx
  change ENNReal.ofReal (W x) ≤ ENNReal.ofReal C * ENNReal.ofReal (f (q x)) at hx
  rw [← ENNReal.ofReal_mul hC.le] at hx
  have hle := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (pf (q x)))).mp hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pos x),
    abs_of_nonneg (Real.rpow_nonneg (pos x) _), ENNReal.toReal_ofReal (pos x), smul_eq_mul,
    ← Real.mul_rpow hC.le (pf _), ← split _ (pos x)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (pos x) hle (sub_nonneg.mpr hp.le)) (pos x)

end MMPCheck.Projective
