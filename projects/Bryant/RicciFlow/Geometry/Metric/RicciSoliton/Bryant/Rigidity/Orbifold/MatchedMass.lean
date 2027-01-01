/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.MassEnd
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.MatchedComparison
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.Completeness
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Mass.Order

/-! # The hypotheses of orbifold mass rigidity for the matched conformal metric -/

set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal

namespace BryantOrbifold

variable {X : Type*} [TopologicalSpace X] {A : Atlas X}

/-- The translated logarithmic conformal factor, as a smooth orbifold function. -/
abbrev SmoothFunction.massExponent (f : SmoothFunction A) (m : BryantModel) (c : ℝ) :=
  f.profile (fun s => m.profiles.logFactor (s + c))
    (m.profiles.logFactor_smooth.comp (contDiff_id.add contDiff_const))

namespace SmoothExterior
variable {g : RiemannianMetric A} {f : SmoothFunction A}
  {N : Type*} [TopologicalSpace N] [ChartedSpace V N] [IsManifold model ∞ N]
  (E : SmoothExterior g f N) (m : BryantModel) {c : ℝ}

/-- The same exterior parametrization for the mass metric. -/
abbrev shifted (c : ℝ) : SmoothExterior (g.conformal (f.massExponent m c)) f N :=
  E.conformalProfile (fun s => m.profiles.logFactor (s + c))
    (m.profiles.logFactor_smooth.comp (contDiff_id.add contDiff_const))

variable [T3Space N] [SigmaCompactSpace N] [T2Space X] [SecondCountableTopology X]
private local instance : MeasurableSpace X := borel X
private local instance : BorelSpace X := ⟨rfl⟩

/-- Integrability of conformal scalar curvature in its own orbifold volume. -/
theorem integrable_shifted_scalar (hs : SolitonEquations g f) (hproper : IsProperMap (f : X → ℝ))
    (hm : HasMatchedEnd E.metric E.potential m.polar.scalar m.polar.radius c) (hc : 0 ≤ c)
    {μ : Measure X} (hμ : (g.conformal (f.massExponent m c)).HasVolume μ) :
    Integrable (g.conformal (f.massExponent m c)).scalar μ := by
  obtain ⟨s, e, h₀, hz, he, ht, hf, _, hsc, hG⟩ := hm
  let χ := (m.massChart h₀ hz).trans e
  let E' := E.shifted m c
  let g' := g.conformal (f.massExponent m c)
  let r₀ := m.massRadius (s + c)
  have hsrc : χ.source = {y | r₀ < ‖y‖} := m.massComposite_source h₀ hz e he
  have hcore : IsCompact (E'.composite χ).targetᶜ :=
    E.mass_target_compact m h₀ hz e he ht hproper hs.potential_nonneg
  let Z := E'.euclideanEnd χ r₀ (m.massRadius_pos hz) hsrc hcore
  have hcomp := E'.end_components χ r₀ (m.massRadius_pos hz) hsrc hcore
  have hrapid := m.massChart_metric_rapid h₀ hz e he hf hG
  obtain ⟨D, _, hd⟩ := paramDensity_eventually_bounded E'.metric χ hrapid
  obtain ⟨C, hC, hdec⟩ := m.massChart_scalar_bound h₀ hz hc e he hf (E.soliton hs) hsc
  obtain ⟨S, hS⟩ := eventually_atTop.mp (eventually_comap.mp (hd.and hdec))
  let R := max (max 1 S) (r₀ + 1)
  let U := {y : V | R < ‖y‖}
  have hr : r₀ < R := (lt_add_one _).trans_le (le_max_right ..)
  have hS' : S ≤ R := (le_max_right ..).trans (le_max_left ..)
  have h1 : 1 ≤ R := (le_max_left ..).trans (le_max_left ..)
  have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hsub : U ⊆ Z.chart.source := fun y hy => Z.source_eq ▸ hr.trans hy
  have hK : IsCompact (Z.chart '' U)ᶜ :=
    E.mass_image_compact m h₀ hz e he ht hf hproper hs.potential_nonneg hr
  let _ : IsLocallyFiniteMeasure μ := hμ.locallyFinite
  apply integrable_of_exterior_power_bound (D := D) μ g'.continuous_scalar Z.chart hU
    (Z.chart.continuousOn.mono hsub) hK (fun _ hy => h1.trans (le_of_lt hy)) hC.le
  · intro y hy
    change |g'.scalar (E'.project (χ y))| ≤ _
    rw [E'.scalar_project]
    exact (hS ‖y‖ (hS'.trans (le_of_lt hy)) y rfl).2
  · apply Z.volume_image_restrict_le g' hμ hcomp hU hsub
    intro y hy
    rw [coordDensity_eq]
    exact (hS ‖y‖ (hS'.trans (le_of_lt hy)) y rfl).1

end SmoothExterior
end BryantOrbifold
