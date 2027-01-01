/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Source.OrbifoldReduction
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Orbifold.DriftConstant
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.End.IntrinsicShell
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.EndMatching.WeakSource

/-! # Law's linear input on the normalized singularity model

Law's corrected paper, arXiv:2505.20576v4, Proposition 3.1, Theorem 3.2 and
Lemma 3.7 give the harmonic fields, local stability and decay modulo Ricci.
For an orbifold the fields and estimates are interpreted on invariant lifts, as
in the Dirichlet construction of the manuscript. The scalar drift constant and
the integrable coordinate errors are derived here on the given normal-flow end.
-/

set_option autoImplicit false
noncomputable section
open Bundle Set Filter Manifold MeasureTheory BryantBlueprint
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Integral.DivergenceTheorem DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace BryantOrbifold

variable {X : Type*} [MetricSpace X] {A : Atlas X}
  {g : RiemannianMetric A} {f : SmoothFunction A}
local notation "L∞" => comap (norm : V → ℝ) atTop

/-- The linear input at the Hamilton scale for the original orbifold. All witnesses
are smooth invariant fields in the original atlas and concern the specified end. -/
def LawSourceInput (G : SphericalEndInput g f) : Prop :=
  ∀ (H : CylindricalModel g f), letI := H.limits.secondCountable
  ∀ (p : X) (C : ℝ) (hC : 0 < C) (hp : ∀ x, f p ≤ f x) (he : ∀ x, g.scalar x + g.energy f x = C),
    let E := G.normalized H p C hC hp he
    LawInput E.exterior E.chart

/-- Weighted control of the two intrinsic errors in the common Cartesian chart.
The single constant in the radial error comes from the PDE on the whole orbifold. -/
theorem SphericalExterior.rotation_weights [SecondCountableTopology X] [ConnectedSpace X]
    (E : SphericalExterior g f) (hs : SolitonEquations g f) (hpr : IsProperMap (f : X → ℝ))
    (hL : LawInput E.exterior E.chart) {K : V →L[ℝ] V} (D : LawRotation E.exterior E.chart K)
    (hK : ∀ z : V, inner ℝ z (K z) = 0) :
    ∃ c : ℝ,
      (∀ y : E.Space, mvfderiv model E.exterior.potential y (D.onExterior.corrected y) =
        c - divergenceG E.exterior.metric D.onExterior.corrected y) ∧
      WeightedShell volume (fun x => radialFieldAction (E.chart.chartField D.onExterior.corrected) x
        - c) ∧
      WeightedShell volume (fun x => √(normSq0S E.exterior.metric (E.chart.chart x) 2
        (correctedStrain E.exterior.metric D.onExterior.strain D.coefficient (E.chart.chart x)))) ∧
      Tendsto (angularError (E.chart.chartField D.onExterior.corrected) K) L∞ (𝓝 0) := by
  let q := E.exterior.metric
  let u := E.exterior.potential
  let W := D.onExterior.corrected
  let h := correctedStrain q D.onExterior.strain D.coefficient
  have hb := E.bounds hs
  have hg := E.chart.weakSphericalGeometry_of_gram hb.uniform_round hb.gram_jets hb.scalar_leading
  have hsol := E.exterior.soliton hs
  have hh := correctedStrain_realizes q u hsol.soliton D.onExterior.field D.coefficient
    D.onExterior.strain D.onExterior.realizes
  obtain ⟨L, hL₀, hvol⟩ := (E.bounds hs).volume_growth
  have hneg := E.exterior.integrable_exp_neg_half_onExterior hs hpr hL₀ hvol
  have hnorm := weightedShell_strainNorm hg h D.onExterior.weighted hneg
  obtain ⟨c, hc⟩ := D.exists_constant hs hpr hK hL.stability
  refine ⟨c, hc, ?_, hnorm, D.onExterior.angularError_tendsto_of_chart hsol hg hK⟩
  have hsrc : ∀ᶠ x in L∞, x ∈ E.chart.chart.source :=
    (tendsto_comap.eventually_gt_atTop E.chart.start).mono fun x hx => (E.chart.source_iff x).mpr hx
  apply hnorm.of_polynomialSize (PolynomialSize.const (1 : ℝ))
  · filter_upwards [hsrc] with x hx
    apply ContinuousAt.sub _ continuousAt_const
    exact (differentiableAt_radialDirection (E.chart.start_pos.trans
      ((E.chart.source_iff x).mp hx))).continuousAt.inner
        (E.chart.chartField_smoothAt W hx).continuousAt
  · filter_upwards [hsrc] with x hx
    let y := E.chart.chart x
    have hdiv := divergence_sq_le_strain q W y (h y) (hh y)
    have hdim : (Module.finrank ℝ V : ℝ) / 4 = 1 := by
      rw [show Module.finrank ℝ V = 4 from finrank_euclideanSpace_fin]
      norm_num
    rw [hdim, one_mul] at hdiv
    rw [E.chart.radialAction_eq_potential_action W hx, hc]
    simp only [sub_sub_cancel_left, abs_neg, norm_one, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact hdiv

end BryantOrbifold
