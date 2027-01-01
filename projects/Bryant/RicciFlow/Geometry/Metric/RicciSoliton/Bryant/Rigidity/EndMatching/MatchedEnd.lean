/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.SourceRound
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.Restrict
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.ModelWitness
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.SlopeFromResidual

/-! # The unique matched end of a steady soliton with exponentially isotropic Ricci

The round leading limit is in the fixed normal-flow angular chart supplied by the
spherical-end theorem. The only exponential input concerns the angular oscillation
of the true scalar and the order-zero tangential trace-free Ricci tensor. The trace,
phase, angular radius, normal speed, and all Cartesian metric jets are derived.
-/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint.NormalEndChart

local notation "I₄" => 𝓘(ℝ, Euc 4)
local notation "∞₄" => comap (norm : Euc 4 → ℝ) atTop
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯} (C : NormalEndChart g f)

/-- A single translation matches the actual scalar and full metric, at every finite
Cartesian derivative order. Its inverse-profile limit and radial phase uniqueness are
included so the choice can be reused in the conformal reconstruction. -/
theorem exists_matchedEnd_of_isotropy {b fB B : ℝ → ℝ} (model : RadialModel b fB)
    (hB : ∀ r > 0, B (fB r) = RadialModel.radialScalar fB r)
    (hsol : PositiveSolitonChart g f) (hround : C.RoundLimit)
    (hg : PolynomialJetGrowth C.gram)
    (hinv : ∃ k : ℕ, ∀ᶠ x in ∞₄, ∀ v : Euc 4, ‖v‖ ^ 2 ≤ ‖x‖ ^ k * C.gram x v v)
    (hscalar : PolynomialJetGrowth (fun x => metricScalarAt g (C.chart x)))
    (hlead : Tendsto (fun s => s * C.rayScalar s) atTop (𝓝 (3 / 2 : ℝ)))
    (hiso : ShellJetDecay (fun x => metricScalarAt g (C.chart x) - C.rayScalar ‖x‖))
    (hshear : C.TangentialRicciSmall) :
    ∃ c : ℝ, HasMatchedEnd g f B (RadialModel.sphereRadius b fB) c ∧
      Tendsto (fun s => Function.invFunOn B (Ioi 0) (C.scalarProfile s) - s) atTop (𝓝 c) ∧
      ∀ e : ℝ, ExpSmall (fun s => C.scalarProfile s - B (s + e)) → e = c := by
  have href := model.referenceScalar hB
  have hBs := model.smooth_scalar hB
  have hmet := C.polynomialMetricBounds_of_gram hg hinv
  have hzero := tendsto_zero_of_mul_argument hlead
  have hF₀ : Tendsto C.scalarProfile atTop (𝓝 0) :=
    hzero.congr' ((eventually_ge_atTop (C.start + 3)).mono
      (fun _ ht => (C.scalarProfile_eq ht).symm))
  have hres := C.expSmall_scalarResidual hsol hmet hiso hshear hzero
  have hF' := slope_zero_of_scalarResidual (S := C.start)
    (C.scalarProfile_smooth.of_le (by decide)).contDiffOn hF₀ hres.tendsto_zero
  obtain ⟨c, hc, hphase, huniq⟩ := C.exists_unique_phase href hsol hmet hiso hshear hlead hF'
  refine ⟨c, ?_, hc, huniq⟩
  have hsc := C.scalar_phase_value hiso hphase
  have hR := C.chartScalar_zero href hsc
  have hp := C.radial_scalar_phase_value href hsol hBs hscalar hiso hphase
  have htrace := C.traceError_value href hsc hp
  apply C.hasMatchedEnd_of_shell (C.shellJetDecay_scalar_phase href hBs hscalar hsc)
  intro v w
  have hbnd := (model.shiftedRadiusSq_bounds c).mono (fun _ h => h.1)
  have hD := C.angularRatioDerivative_value hR htrace hg hshear hbnd v w
  have hratio := C.angularRatioError_value hsol hround model hB hR v w hD
  have htan := C.angularComponent_value model v w hratio
  exact C.shellJetDecay_metric_phase model hB hg v w (C.metric_phase_value href hsc v w htan)

/-- The matched shell functions are attached to the global honest normalized Bryant model. -/
theorem exists_bryant_matchedEnd_of_coordinateBounds (m : BryantModel)
    (hsol : PositiveSolitonChart g f)
    (hround : C.RoundLimit) (hg : PolynomialJetGrowth C.gram)
    (hinv : ∃ k : ℕ, ∀ᶠ x in ∞₄, ∀ v : Euc 4, ‖v‖ ^ 2 ≤ ‖x‖ ^ k * C.gram x v v)
    (hscalar : PolynomialJetGrowth (fun x => metricScalarAt g (C.chart x)))
    (hlead : Tendsto (fun s => s * C.rayScalar s) atTop (𝓝 (3 / 2 : ℝ)))
    (hiso : ShellJetDecay (fun x => metricScalarAt g (C.chart x) - C.rayScalar ‖x‖))
    (hshear : C.TangentialRicciSmall) :
    ∃ c : ℝ, HasMatchedEnd g f m.polar.scalar m.polar.radius c := by
  obtain ⟨c, hm, _⟩ := C.exists_matchedEnd_of_isotropy (B := m.polar.scalar) m.radial
    (fun r hr => m.profiles.scalar_value r hr.le) hsol hround hg hinv hscalar hlead hiso hshear
  exact ⟨c, hm⟩

/-- All scalar and inverse metric jet inputs of the matching proof reduce to the
coordinate metric jets and the order-zero spherical asymptotics. -/
theorem exists_bryant_matchedEnd (m : BryantModel) (hsol : PositiveSolitonChart g f)
    (hround : C.UniformRoundLimit) (hg : PolynomialJetGrowth C.gram)
    (hlead : Tendsto (fun x => ‖x‖ * metricScalarAt g (C.chart x)) ∞₄ (𝓝 (3 / 2 : ℝ)))
    (hiso : ShellJetDecay (fun x => metricScalarAt g (C.chart x) - C.rayScalar ‖x‖))
    (hshear : C.TangentialRicciSmall) :
    ∃ c : ℝ, HasMatchedEnd g f m.polar.scalar m.polar.radius c := by
  have hR := C.scalar_zero_of_leading hlead
  have hnorth : Tendsto (fun s : ℝ => s • north) atTop ∞₄ := by
    rw [tendsto_comap_iff]
    apply tendsto_id.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    simp [norm_smul, abs_of_pos hs]
  have hlead' : Tendsto (fun s => s * C.rayScalar s) atTop (𝓝 (3 / 2 : ℝ)) := by
    apply (hlead.comp hnorth).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    simp [rayScalar, norm_smul, abs_of_pos hs]
  exact C.exists_bryant_matchedEnd_of_coordinateBounds m hsol (hround.pointwise C) hg
    ⟨1, by simpa only [pow_one] using hround.inverse_ellipticity C hR⟩
    (C.polynomial_chartScalar hg hR) hlead' hiso hshear

end BryantBlueprint.NormalEndChart
