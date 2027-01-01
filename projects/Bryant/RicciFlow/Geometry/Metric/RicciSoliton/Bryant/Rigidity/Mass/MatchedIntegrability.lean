/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.Integrability

/-! # Integrability in the global Riemannian volume of the shifted soliton -/

open Set Filter Manifold MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
noncomputable section
namespace BryantBlueprint.BryantModel
local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "L∞" => comap (norm : Euc 4 → ℝ) atTop
private local instance : MeasurableSpace (Euc 4) := borel (Euc 4)
private local instance : BorelSpace (Euc 4) := ⟨rfl⟩
variable (m : BryantModel) {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M]
  [IsManifold I₄ ∞ M] [T3Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} {c : ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The scalar of the shifted metric is integrable with respect to its own volume. -/
theorem integrable_shifted_scalar (hsol : NormalizedSmoothSoliton g f)
    (hm : HasMatchedEnd g f m.polar.scalar m.polar.radius c) :
    Integrable (metricScalarAt (m.shiftedMetric g f c))
      (riemannianVolumeMeasure (I := I₄) (M := M) (m.shiftedMetric g f c)) := by
  have hphase := hm.phase_nonneg hsol m.reference m.profiles.scalar_smooth
    (m.profiles.tip_scalar m.radial) (m.profiles.tip_scalar_deriv m.radial).deriv
  obtain ⟨s, e, hs, hc, he, ht, hf, _, hsc, hG⟩ := hm
  let χ := (m.massChart hs hc).trans e
  let g' := m.shiftedMetric g f c
  let μ := riemannianVolumeMeasure (I := I₄) (M := M) g'
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts
    (I := I₄) (M := M) g'
  have hR := m.massChart_metric_rapid hs hc e he hf hG
  obtain ⟨D, _, hd⟩ := paramDensity_eventually_bounded g' χ hR
  obtain ⟨A, hA, ha⟩ := m.massChart_scalar_bound hs hc hphase e he hf hsol.toChart hsc
  obtain ⟨S, hS⟩ := eventually_atTop.mp (eventually_comap.mp (hd.and ha))
  let r := max (max 1 S) (m.massRadius (s + c) + 1)
  let U := {y : Euc 4 | r < ‖y‖}
  have hr : m.massRadius (s + c) < r :=
    (lt_add_one _).trans_le (le_max_right ..)
  have hS' : S ≤ r := (le_max_right ..).trans (le_max_left ..)
  have hr' : 1 ≤ r := (le_max_left ..).trans (le_max_left ..)
  have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hsub : U ⊆ χ.source := by
    rw [m.massComposite_source hs hc e he]
    exact fun y hy => hr.trans hy
  have hK := m.massChart_compact_complement hs hc e he ht hf hsol.2.2.2.2.1 hsol.2.2.2.2.2.1 hr
  exact integrable_of_exterior_power_bound μ (metricScalar_smooth g').continuous χ hU
    (χ.contMDiffOn_toFun.continuousOn.mono hsub) hK (fun y hy => hr'.trans (le_of_lt hy)) hA.le
    (fun y hy => (hS ‖y‖ (hS'.trans (le_of_lt hy)) y rfl).2)
    (volume_image_restrict_le g' χ hU hsub (fun y hy => (hS ‖y‖ (hS'.trans (le_of_lt hy)) y rfl).1))

end BryantBlueprint.BryantModel
