/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.EulerCoefficient
import RicciFlow.Analysis.Calculus.ScalarTailInverse

/-! # Inverse flat radius on the positive mass end

The inverse maps every strictly positive Euclidean radius to an actual positive potential.
Its derivative is computed from the model warping and the positive Hamilton branch.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace BryantBlueprint.RadialModel

/-- Positive model potential as a function of flattened Euclidean radius. -/
def inverseFlatRadius (A f : ℝ → ℝ) : ℝ → ℝ := Function.invFunOn (flatRadius A f) (Ioi 0)

variable {A b f : ℝ → ℝ} (P : SmoothModelProfiles A f) (h : RadialModel b f)
  (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1) (hp : ∀ t, 0 < A t)
  (hb : ∀ r > 0, b r = r * A (r ^ 2))

include h hA h0 hp hb

/-- Every large positive potential reaches a large Euclidean radius. -/
theorem flatRadius_atTop : Tendsto (flatRadius A f) atTop atTop := by
  refine ((h.radius_atTop hA h0 hp hb).comp h.inverseRadius_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs using (ite_eq_left hs).symm

include P

/-- Both complete positive rays correspond under the flat radial diffeomorphism. -/
theorem flatRadius_image : flatRadius A f '' Ioi 0 = Ioi 0 := by
  have hh := (h.flatRadius_continuous hA hp).image_Ioi_of_strictMonoOn
    (h.flatRadius_strictMono hA h0 hp P) (h.flatRadius_atTop hA h0 hp hb)
  simpa [flatRadius] using hh

/-- The identity `ρ′=ρ/K`, where `K=b_B√(1-B)`. -/
theorem hasDeriv_flatRadius_euler {s : ℝ} (hs : 0 < s) :
    HasDerivAt (flatRadius A f)
      (flatRadius A f s / eulerCoefficient P.scalar (sphereRadius b f) s) s := by
  obtain ⟨r, hr, rfl⟩ := h.potential_onto hs
  have hr' : 0 < r := hr
  apply (P.flatRadius_derivative h hA h0 hp hs).congr_deriv
  rw [P.logFactor_value r hr'.le, Real.exp_log (Flattening.factor_pos hp _),
    h.flatRadius_potential hr'.le, eulerCoefficient, h.sphereRadius_potential hr'.le, hb _ hr']
  dsimp [Flattening.factor, Flattening.radius]
  field_simp [hr'.ne']

/-- Smooth inverse, both pointwise inverse identities and the Euclidean radial derivative. -/
theorem inverseFlatRadius_data :
    ContDiffOn ℝ ∞ (inverseFlatRadius A f) (Ioi 0) ∧
    (∀ t > 0, 0 < inverseFlatRadius A f t ∧ flatRadius A f (inverseFlatRadius A f t) = t ∧
      HasDerivAt (inverseFlatRadius A f)
        (eulerCoefficient P.scalar (sphereRadius b f) (inverseFlatRadius A f t) / t) t) ∧
    ∀ s > 0, inverseFlatRadius A f (flatRadius A f s) = s := by
  let K := eulerCoefficient P.scalar (sphereRadius b f)
  let ρ := flatRadius A f
  have hm := (h.flatRadius_strictMono hA h0 hp P).mono Ioi_subset_Ici_self
  have hK (s : ℝ) (hs : 0 < s) : 0 < K s := by
    have hrad : 0 < sphereRadius b f s := by
      simp only [sphereRadius, ite_eq_left hs]
      exact h.warp_pos _ (h.potential_onto.mapsTo_invFunOn hs)
    exact mul_pos hrad (Real.sqrt_pos.mpr (sub_pos.mpr
      ((h.referenceScalar (fun r hr => P.scalar_value r hr.le)).range_pos hs).2))
  obtain ⟨hs, hr, hl⟩ := ScalarTailInverse.canonical_inverse_on_open_tail
    (h.flatRadius_smooth hA hp) hm.injOn (h.flatRadius_image P hA h0 hp hb)
    (fun s hs => h.hasDeriv_flatRadius_euler P hA h0 hp hb hs)
    (fun s hs => div_pos (h.flatRadius_pos hs) (hK s hs))
  refine ⟨hs, fun t ht => ?_, hl⟩
  obtain ⟨hu, hv, hd⟩ := hr t ht
  refine ⟨hu, hv, hd.congr_deriv ?_⟩
  change 1 / (ρ (inverseFlatRadius A f t) / K (inverseFlatRadius A f t)) = K _ / t
  change ρ (inverseFlatRadius A f t) = t at hv
  rw [hv, one_div, inv_div]

/-- The inverse radial coordinate tends to infinity with Euclidean radius. -/
theorem inverseFlatRadius_atTop : Tendsto (inverseFlatRadius A f) atTop atTop := by
  let ρ := flatRadius A f
  let S := inverseFlatRadius A f
  obtain ⟨_, hi, _⟩ := h.inverseFlatRadius_data P hA h0 hp hb
  apply tendsto_atTop.mpr
  intro K
  let R := max K 1
  have hpR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [eventually_gt_atTop (ρ R), eventually_gt_atTop (0 : ℝ)] with t ht hp'
  have hge : R ≤ S t := by
    by_contra! hh
    have h' := h.flatRadius_strictMono hA h0 hp P (hi t hp').1.le hpR.le hh
    rw [(hi t hp').2.1] at h'
    exact ht.not_gt h'
  exact (le_max_left ..).trans hge

omit P in
/-- The potential is sublinear in flat radius, a consequence of `log ρ ∼ √s`. -/
theorem potential_div_flatRadius :
    Tendsto (fun s => s / flatRadius A f s) atTop (𝓝 0) := by
  let ρ := flatRadius A f
  have hlog := h.log_flatRadius_div_sqrt hA h0 hp hb
  have hr : Tendsto (fun s => √s / Real.log (ρ s)) atTop (𝓝 1) := by
    simpa only [Pi.inv_apply, inv_div, inv_one] using hlog.inv₀ one_ne_zero
  have ht : Tendsto (fun s => Real.log (ρ s)) atTop atTop :=
    Real.tendsto_log_atTop.comp (h.flatRadius_atTop hA h0 hp hb)
  have hh := (hr.pow 2).mul ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp ht)
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), ht.eventually_gt_atTop 0] with s hs hl
  change (√s / Real.log (ρ s)) ^ 2 * (Real.log (ρ s) ^ 2 * Real.exp (-Real.log (ρ s))) = _
  have hpos : 0 < ρ s := h.flatRadius_pos hs
  rw [Real.exp_neg, Real.exp_log hpos]
  change (√s / Real.log (ρ s)) ^ 2 * (Real.log (ρ s) ^ 2 * (ρ s)⁻¹) = s / ρ s
  field_simp [(show 0 < Real.log (ρ s) from hl).ne', hpos.ne']
  exact Real.sq_sqrt hs.le

end BryantBlueprint.RadialModel
