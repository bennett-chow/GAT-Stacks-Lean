/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.ModelWitness
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.MassCoordinateJets
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.Decay

/-! # The mass coordinate of the same normalized Bryant model as the scalar comparison -/

open Set Filter Manifold
open scoped Topology ContDiff Manifold
noncomputable section
namespace BryantBlueprint.BryantModel
open RadialModel
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop
variable (m : BryantModel)

/-- Euclidean conformal radius at a given Bryant potential. -/
abbrev massRadius := flatRadius m.A m.radialPotential

/-- Positive Bryant potential at a given Euclidean conformal radius. -/
abbrev massPotential := inverseFlatRadius m.A m.radialPotential

theorem massRadius_monotone : StrictMonoOn m.massRadius (Ici 0) :=
  m.radial.flatRadius_strictMono m.smoothA m.unitA m.positiveA m.profiles

theorem massRadius_pos {s : ℝ} (hs : 0 < s) : 0 < m.massRadius s := by
  have h := m.massRadius_monotone (show (0 : ℝ) ∈ Ici 0 from self_mem_Ici) hs.le hs
  simpa [massRadius, flatRadius] using h

theorem massRadius_smooth : ContDiffOn ℝ ∞ m.massRadius (Ioi 0) :=
  m.radial.flatRadius_smooth m.smoothA m.positiveA

theorem massRadius_mul (s : ℝ) (hs : 0 < s) :
    Real.exp (m.profiles.logFactor s) * m.polar.radius s = m.massRadius s := by
  obtain ⟨r, hr, rfl⟩ := m.radial.potential_onto hs
  change Real.exp _ * sphereRadius m.warp m.radialPotential (m.radialPotential r) =
    flatRadius m.A m.radialPotential (m.radialPotential r)
  rw [m.profiles.logFactor_value r hr.le, Real.exp_log (Flattening.factor_pos m.positiveA _),
    m.radial.sphereRadius_potential hr.le, m.radial.flatRadius_potential hr.le]
  change (Flattening.scale m.A (r ^ 2) / m.A (r ^ 2)) * (r * m.A (r ^ 2)) =
    r * Flattening.scale m.A (r ^ 2)
  field_simp [(m.positiveA (r ^ 2)).ne']

theorem massInverse :
    ContDiffOn ℝ ∞ m.massPotential (Ioi 0) ∧
    (∀ t > 0, 0 < m.massPotential t ∧ m.massRadius (m.massPotential t) = t ∧
      HasDerivAt m.massPotential
        (eulerCoefficient m.polar.scalar m.polar.radius (m.massPotential t) / t) t) ∧
    ∀ s > 0, m.massPotential (m.massRadius s) = s :=
  m.radial.inverseFlatRadius_data m.profiles m.smoothA m.unitA m.positiveA (fun _ _ => rfl)

theorem massPotential_atTop : Tendsto m.massPotential atTop atTop :=
  m.radial.inverseFlatRadius_atTop m.profiles m.smoothA m.unitA m.positiveA (fun _ _ => rfl)

theorem levelRadius_smooth : ContDiffOn ℝ ∞ m.polar.radius (Ioi 0) := by
  have he := m.radial.smooth_warp.comp_contDiffOn m.radial.smooth_inverseRadius
  apply he.congr
  intro s hs
  change sphereRadius m.warp m.radialPotential s = _
  simp [sphereRadius, show 0 < s from hs]

/-- Shifted mass radius retains sublinear logarithm in the original shell variable. -/
theorem log_shift_massRadius_sublinear (c : ℝ) :
    Tendsto (fun s => Real.log (m.massRadius (s + c)) / s) atTop (𝓝 0) := by
  have hlog := tendsto_log_radius_div_of_sqrt (m.radial.log_flatRadius_div_sqrt
    m.smoothA m.unitA m.positiveA (fun _ _ => rfl))
  have htop : Tendsto (fun s : ℝ => s + c) atTop atTop :=
    tendsto_atTop_add_const_right _ c tendsto_id
  have hratio : Tendsto (fun s : ℝ => (s + c) / s) atTop (𝓝 1) := by
    have hlim := tendsto_const_nhds (x := (1 : ℝ)) |>.add
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul c)
    rw [mul_zero, add_zero] at hlim
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    change 1 + c * s⁻¹ = (s + c) / s
    field_simp
  have hh := (hlog.comp htop).mul hratio
  rw [zero_mul] at hh
  apply hh.congr'
  filter_upwards [htop.eventually (eventually_gt_atTop (0 : ℝ))] with s hs
  change Real.log (m.massRadius (s + c)) / (s + c) * ((s + c) / s) = _
  field_simp

/-- Derivative bounds for the two radial factors in Cartesian coordinates. -/
theorem mass_factor_jets (c : ℝ) :
    PolynomialDerivativesAtTop (fun r => (m.massPotential r - c) / r) ∧
      PolynomialDerivativesAtTop (fun r => 1 / m.polar.radius (m.massPotential r)) := by
  have h := m.radial.massCoordinate_polynomial_jets m.profiles m.smoothA m.unitA m.positiveA
    (fun _ _ => rfl) c
  exact ⟨fun j => (h j).1, fun j => (h j).2⟩

end BryantBlueprint.BryantModel
