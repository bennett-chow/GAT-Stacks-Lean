/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.TraceCoefficient
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.ScalarFields
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.Decay

/-! # Polynomial Cartesian jets of the exact translated Bryant shell metric -/

noncomputable section
open Set Filter Topology
open scoped ContDiff InnerProductSpace
open DifferentialGeometry
namespace BryantBlueprint

namespace RadialModel
variable {b f B : ℝ → ℝ} (h : RadialModel b f)
include h

/-- Smoothness of the potential-coordinate warp on the positive branch. -/
theorem sphereRadius_smooth : ContDiffOn ℝ ∞ (sphereRadius b f) (Ioi 0) := by
  apply (h.smooth_warp.comp_contDiffOn h.smooth_inverseRadius).congr
  intro s hs
  simp [sphereRadius, show 0 < s from hs]

/-- All derivatives of the translated physical level radius have polynomial growth. -/
theorem shifted_radius_polynomial (hB : ∀ r > 0, B (f r) = radialScalar f r) (c : ℝ) :
    PolynomialDerivativesAtTop (fun s => sphereRadius b f (s + c)) := by
  intro j
  have href := h.referenceScalar hB
  obtain ⟨K, hK, hD⟩ := href.derivatives_le_of_log_slope sphereLogSlope
    (by unfold sphereLogSlope; fun_prop) (fun t ht => h.sphereRadius_derivative hB ht) j
  refine ⟨2, ?_⟩
  filter_upwards [(tendsto_atTop_add_const_right atTop c tendsto_id).eventually hD,
    h.shiftedRadiusSq_bounds c, eventually_ge_atTop (max 1 K)] with s hd hb hs
  have hs₁ : 1 ≤ s := (le_max_left ..).trans hs
  have hs₀ : 0 ≤ s := by linarith
  have ht : |sphereRadius b f (s + c)| ≤ s := by
    apply (sq_le_sq₀ (abs_nonneg _) hs₀).mp
    rw [sq_abs]
    exact hb.2
  rw [iteratedDeriv_comp_add_const, Real.norm_eq_abs]
  exact hd.trans ((mul_le_mul ((le_max_right ..).trans hs) ht (abs_nonneg _) hs₀).trans_eq
    (sq s).symm)

end RadialModel

/-- All derivatives of the translated radial metric coefficient are bounded on the tail,
as this coefficient is the third component of the reference autonomous state. -/
theorem ReferenceScalar.shifted_lapse_polynomial {B : ℝ → ℝ} (hB : ReferenceScalar B) (c : ℝ) :
    PolynomialDerivativesAtTop (fun s => (1 - B (s + c))⁻¹) := by
  intro j
  have hh := hB.jet_le_weight (K := fun _ => 1) (fun _ => 0)
    (fun y => y.2.2) contDiff_const (by fun_prop)
    (fun s _ => by simpa using hasDerivAt_const s (1 : ℝ)) j
  obtain ⟨K, _, hK⟩ := hh
  have hd : ∀ᶠ s in atTop, |iteratedDeriv j (fun t => (1 - B t)⁻¹) s| ≤ K := by
    simpa [scalarState] using hK
  refine ⟨1, ?_⟩
  filter_upwards [(tendsto_atTop_add_const_right atTop c tendsto_id).eventually hd,
    eventually_ge_atTop K] with s he hs
  have he' := congrFun (iteratedDeriv_comp_add_const (n := j) (f := fun t => (1 - B t)⁻¹)
    (s := c)) s
  rw [he', pow_one]
  exact he.trans hs

private abbrev ComponentControl (S : ℝ) (u : Euc 4 → ℝ) : Prop :=
  ContDiffOn ℝ ∞ u {x | S < ‖x‖} ∧ PolynomialJetGrowth u

private theorem ComponentControl.const (S k : ℝ) : ComponentControl S (fun _ => k) :=
  ⟨contDiffOn_const, polynomialJetGrowth_of_temperate (.const _)⟩

private theorem ComponentControl.mul {S : ℝ} {u v : Euc 4 → ℝ}
    (hu : ComponentControl S u) (hv : ComponentControl S v) :
    ComponentControl S (fun x => u x * v x) :=
  ⟨hu.1.mul hv.1, PolynomialJetGrowth.smul_on (isOpen_lt continuous_const continuous_norm)
    (tendsto_comap.eventually (eventually_gt_atTop S)) hu.1 hv.1 hu.2 hv.2⟩

private theorem ComponentControl.sub {S : ℝ} {u v : Euc 4 → ℝ}
    (hu : ComponentControl S u) (hv : ComponentControl S v) :
    ComponentControl S (fun x => u x - v x) :=
  ⟨hu.1.sub hv.1, PolynomialJetGrowth.sub_on (isOpen_lt continuous_const continuous_norm)
    (tendsto_comap.eventually (eventually_gt_atTop S)) hu.1 hv.1 hu.2 hv.2⟩

private theorem ComponentControl.add {S : ℝ} {u v : Euc 4 → ℝ}
    (hu : ComponentControl S u) (hv : ComponentControl S v) :
    ComponentControl S (fun x => u x + v x) := by
  simpa only [neg_one_mul, sub_neg_eq_add] using hu.sub ((ComponentControl.const S (-1)).mul hv)

private theorem ComponentControl.radial {S T : ℝ} (hS : 0 ≤ S) (hT : T ≤ S)
    {q : ℝ → ℝ} (hq : ContDiffOn ℝ ∞ q (Ioi T)) (hp : PolynomialDerivativesAtTop q) :
    ComponentControl S (fun x => q ‖x‖) := by
  refine ⟨?_, polynomialJetGrowth_radial hq hp⟩
  intro x hx
  have hq' := hq.contDiffAt (Ioi_mem_nhds (hT.trans_lt hx))
  have hn := contDiffAt_norm (n := ∞) ℝ (norm_pos_iff.mp (hS.trans_lt hx))
  exact (hq'.comp x hn).contDiffWithinAt

/-- Cartesian derivatives of the model metric coefficients obey polynomial bounds for
every fixed pair of coordinate vectors. -/
theorem RadialModel.polynomial_shellForm {b f B : ℝ → ℝ} (h : RadialModel b f)
    (hB : ∀ r > 0, B (f r) = RadialModel.radialScalar f r) (c : ℝ) (v w : Euc 4) :
    PolynomialJetGrowth (fun x => shellForm B (RadialModel.sphereRadius b f) c x v w) := by
  let S := max 0 (-c)
  have hS : 0 ≤ S := le_max_left ..
  have hT : -c ≤ S := le_max_right ..
  have href := h.referenceScalar hB
  have hA : ContDiffOn ℝ ∞ (fun t => (1 - B t)⁻¹) (Ioi 0) :=
    (contDiffOn_const.sub (h.smooth_scalar hB)).inv
      (fun t ht => (sub_pos.mpr (href.range_pos ht).2).ne')
  have hAc := ComponentControl.radial hS hT (smooth_shifted_profile hA c)
    (href.shifted_lapse_polynomial c)
  have hW := ComponentControl.radial hS hT (smooth_shifted_profile h.sphereRadius_smooth c)
    (h.shifted_radius_polynomial hB c)
  have hr : ComponentControl S (fun x => ‖x‖⁻¹) := by
    apply ComponentControl.radial (q := fun t : ℝ => t⁻¹) hS hS
      (contDiffOn_id.inv (fun t (ht : 0 < t) => ht.ne'))
    simpa only [Real.rpow_neg_one] using polynomialDerivativesAtTop_rpow (-1)
  have hi (z : Euc 4) : ComponentControl S (fun x => ⟪x, z⟫_ℝ) :=
    ⟨(contDiff_id.inner ℝ contDiff_const).contDiffOn,
      polynomialJetGrowth_of_temperate (Function.hasTemperateGrowth_inner_left z)⟩
  have hN := (hr.mul (hi v)).mul (hr.mul (hi w))
  have hQ := hW.mul hr
  have ht := (hAc.mul hN).add ((hQ.mul hQ).mul ((ComponentControl.const S ⟪v, w⟫_ℝ).sub hN))
  simpa only [shellForm, real_inner_smul_left, div_eq_mul_inv, sq] using ht.2

end BryantBlueprint
