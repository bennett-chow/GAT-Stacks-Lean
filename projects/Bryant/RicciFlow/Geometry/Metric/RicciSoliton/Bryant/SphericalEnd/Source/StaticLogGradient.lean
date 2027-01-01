/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StationaryHeat
import RicciFlow.Bamler.MetricFlow.Lipschitz
import DifferentialGeometry.Geometry.Operator.Gradient.LipschitzBound

/-! # A global log-gradient bound for positive regularizations of the source heat flow

Bamler's Gaussian regularization implies Lipschitz contraction, and a smooth
compactly supported test has a finite Lipschitz constant on the complete
physical manifold. After adding a positive constant, the log-gradient is
therefore bounded on the full spacetime slab. This controls the spatial
drift in the cutoff maximum principle for the Li--Yau quantity.
-/
open Set MeasureTheory Real Bamler MetricFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Riemannian
open scoped NNReal ENNReal Topology Manifold ContDiff
namespace BryantBlueprint.SphericalEnd
noncomputable section
universe u v
variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [T2Space M] [ConnectedSpace M] [I.Boundaryless]
  {J : Set ℝ} {F : MetricFlow.{v} J} (e : SliceCoordinates M F)
  (g : SmoothRiemannianMetric I M)
  (hd : ∀ t x y, edist (e t x) (e t y) = riemannianEDistOf g x y)

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] [T2Space M] [ConnectedSpace M]
  [I.Boundaryless] in
include hd in
/-- The metric-flow heat contraction uses the same physical length metric at every time. -/
theorem kernelEvolutionIn_edist_le_of_lipschitz
    {φ : M → ℝ} (hφ : Continuous φ) (hK : HasCompactSupport φ)
    {C : ℝ≥0} (hC : ∀ x y, edist (φ x) (φ y) ≤ C * riemannianEDistOf g x y)
    (s t : J) (hst : s ≤ t) (x y : M) :
    edist (kernelEvolutionIn e s φ t x) (kernelEvolutionIn e s φ t y) ≤
      C * riemannianEDistOf g x y := by
  let ψ := φ ∘ (e s).symm
  have hψ : LipschitzWith C ψ := fun a b => by
    change edist (φ ((e s).symm a)) (φ ((e s).symm b)) ≤ _
    simpa only [(e s).apply_symm_apply] using
      (hC ((e s).symm a) ((e s).symm b)).trans_eq
        (congrArg ((C : ℝ≥0∞) * ·) (hd s ((e s).symm a) ((e s).symm b)).symm)
  have hi (z : F.Slice t) : Integrable ψ (F.kernel s t hst z) :=
    (hφ.comp (e s).symm.continuous).integrable_of_hasCompactSupport
      (hK.comp_homeomorph (e s).symm)
  have H := F.lipschitzWith_heat s t hst ψ hψ hi (e t x) (e t y)
  have hh : (t : ℝ) ∈ J ∧ (s : ℝ) ≤ t := ⟨t.property, hst⟩
  unfold kernelEvolutionIn
  rw [dite_eq_left hh, dite_eq_left hh]
  simpa only [hd, ψ, Function.comp_apply] using H

private theorem lipschitzOnWith_log_positive {ε : ℝ≥0} (hε : 0 < ε) :
    LipschitzOnWith ε⁻¹ Real.log (Ici (ε : ℝ)) := by
  apply (convex_Ici (ε : ℝ)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (f' := fun r => r⁻¹)
  · intro r hr
    have hp : (0 : ℝ) < ε := by exact_mod_cast hε
    exact (Real.hasDerivAt_log (ne_of_gt (hp.trans_le hr))).hasDerivWithinAt
  intro r hr
  have hr' : (0 : ℝ) < r := lt_of_lt_of_le (by exact_mod_cast hε) hr
  change |r⁻¹| ≤ ((ε : ℝ)⁻¹)
  rw [abs_of_pos (inv_pos.mpr hr')]
  exact inv_anti₀ (by exact_mod_cast hε) hr

include hd in
/-- Uniform gradient control for all rows on smooth compact nonnegative data.
The positive regularization avoids a lower-bound assumption on the test. -/
theorem exists_bound_log_gradient_kernelEvolutionIn
    (hg : RiemannianMetricComplete g) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hK : HasCompactSupport φ) (hn : ∀ x, 0 ≤ φ x)
    (ε : ℝ≥0) (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ (s t : J), s ≤ t → ∀ x : M,
      let u := fun y => Real.log (kernelEvolutionIn e s φ t y + ε)
      Real.sqrt (g.inner x (gradFun g u x) (gradFun g u x)) ≤ C := by
  obtain ⟨L, hL⟩ := exists_lipschitz_constant_of_smooth_compact_support g hg hφ hK
  refine ⟨ε⁻¹ * L, fun s t hst x => grad_norm_le_lip_all g (fun y z => ?_)⟩
  have hr (y : M) : kernelEvolutionIn e s φ t y + ε ∈ Ici (ε : ℝ) :=
    le_add_of_nonneg_left (kernelEvolutionIn_nonneg e s hn t y)
  have H := lipschitzOnWith_log_positive hε (hr y) (hr z)
  rw [edist_add_right] at H
  apply H.trans
  rw [ENNReal.coe_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (kernelEvolutionIn_edist_le_of_lipschitz e g hd hφ.continuous hK hL s t hst y z) zero_le

end
end BryantBlueprint.SphericalEnd
