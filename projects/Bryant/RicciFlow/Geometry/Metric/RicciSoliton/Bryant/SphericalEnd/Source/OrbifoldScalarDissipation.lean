/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldScalarEnergy
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.StaticOrbifoldGenerator
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SteadyScalarDissipation

/-! # Local Ricci dissipation of the true orbifold heat-kernel rows -/
noncomputable section
open Set Filter MeasureTheory Manifold Bamler Topology
open scoped ENNReal NNReal ContDiff Manifold Topology
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle BryantBlueprint BryantBlueprint.SphericalEnd
namespace BryantOrbifold
universe u v
variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}
    {G : MetricFlow.{v} (Iio (0 : ℝ))} {e : SliceCoordinates X G} {d : Iio (0 : ℝ) → X → X → ℝ≥0∞}

/-- Every compact lower test for twice the squared orbifold Ricci norm
gives a uniform second-order remainder on every two-time row. -/
theorem CylindricalModel.scalar_dissipation_step (S : CylindricalModel g f)
    (he : IsGeometricPresentation e d (SmoothOnLifts A) (fun _ => driftedHeatOperator g f))
    (w : SmoothFunction A) (hs : HasCompactSupport (w : X → ℝ))
    (hwr : ∀ x, w x ≤ g.ricciDissipation x) :
    ∃ C : ℝ≥0, ∀ (t : Iio (0 : ℝ)) (s : Iio (t : ℝ)) (q : X),
      let τ := (t : ℝ) - s
      (∫ y, g.scalar y ∂(backwardProbabilityIn e t q s : Measure X)) ≤
        g.scalar q - τ * w q + (C : ℝ) * τ ^ 2 := by
  let : ConnectedSpace X := S.connected
  let : CompleteSpace X := S.complete
  let : ProperSpace X := properSpace_of_complete_chain_metric S.length
  obtain ⟨E,hE⟩ := constant_hamilton_energy S.steady
  obtain ⟨J,hJ⟩ := exists_abs_driftedHeatOperator_le g f w hs
  obtain ⟨K,hK⟩ := (hs.isCompact_range w.continuous).exists_bound_of_continuousOn
    (f := id) continuous_id.continuousOn
  refine ⟨J,?_⟩
  intro t s q
  let a : Iio (0 : ℝ) := ⟨s,(mem_Iio.mp s.property).trans (mem_Iio.mp t.property)⟩
  let τ := (t:ℝ)-s
  let V (r : ℝ) : SmoothFunction A :=
    ⟨fun x => g.scalar x - (r-a)*w x + (J:ℝ)*(r-a)^2/2,fun p => by
      change ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun z =>
        g.smoothScalar.lift p z - (r-a)*w.lift p z + (J:ℝ)*(r-a)^2/2)
      exact ((g.smoothScalar.lift p).contMDiff.sub
        (contMDiff_const.mul (w.lift p).contMDiff)).add contMDiff_const⟩
  let dV := fun (r : ℝ) x => -w x + (J:ℝ)*(r-a)
  have hR (x : X) : g.smoothScalar x ≤ E := by
    rw [← hE x]
    exact le_add_of_nonneg_right (metric_inner_self_nonneg (g.lift x) _ _)
  apply le_trans (b := V t q)
  · apply integral_le_of_orbifold_compact_minorants (backwardProbabilityIn e t q s)
      g.smoothScalar S.scalar_nonneg hR
    intro φ hφ hp hin
    rw [integral_backwardProbabilityIn e t q s φ.continuous]
    apply S.kernelEvolution_le_supersolution he a t s.property (fun _ h => h.2.trans_lt t.property)
      V dV _ _ _ _ φ hφ hp _ t ⟨s.property.le,le_rfl⟩ q
    · have hc := g.continuous_scalar
      have hw := w.continuous
      change ContinuousOn (fun z : ℝ × X => g.scalar z.2-(z.1-a)*w z.2+(J:ℝ)*(z.1-a)^2/2) _
      fun_prop
    · refine ⟨-τ*max K 0,fun r hr x => ?_⟩
      change _ ≤ g.scalar x - (r-a)*w x + (J:ℝ)*(r-a)^2/2
      have hw' : w x ≤ max K 0 := (le_abs_self _).trans ((hK _ ⟨x,rfl⟩).trans (le_max_left _ _))
      have hb := mul_le_mul_of_nonneg_left hw' (sub_nonneg.mpr hr.1)
      have ht := mul_le_mul_of_nonneg_right (sub_le_sub_right hr.2 (a:ℝ)) (le_max_right K 0)
      change (r-a)*max K 0 ≤ τ*max K 0 at ht
      linarith only [hb,ht,mul_nonneg J.coe_nonneg (sq_nonneg (r-(a:ℝ))),S.scalar_nonneg x]
    · intro r _ x
      have h1 := (hasDerivAt_id r).sub_const (a:ℝ)
      have ht := ((h1.mul_const (w x)).const_sub (g.scalar x)).add
        (((h1.pow 2).const_mul (J:ℝ)).div_const 2)
      change HasDerivWithinAt (fun z : ℝ => g.scalar x - (z-a)*w x + (J:ℝ)*(z-a)^2/2) _ _ r
      convert ht.hasDerivWithinAt using 1 <;> first | rfl | dsimp only [dV,id_eq]; ring
    · intro r hr x
      have hlift : (V r).lift x = scalarTestBarrier (g.lift x) (w.lift x) J (r-a) := by
        ext z
        change g.scalar ((A.chart x).project z) - (r-a)*w.lift x z + (J:ℝ)*(r-a)^2/2 =
          metricScalarAt (g.lift x) z + -(r-a)*w.lift x z + (J:ℝ)*(r-a)^2/2
        rw [g.scalar_project]
        ring
      rw [driftedHeatOperator_eq_weightedLift,hlift]
      have hj := (abs_le.mp (hJ x)).1
      rw [driftedHeatOperator_eq_weightedLift] at hj
      have h := weighted_scalarTestBarrier_le (S.steady x) (w.lift x) (sub_nonneg.mpr hr.1.le)
        (A.chart x).origin hj (by
          simpa only [SmoothFunction.lift_apply,A.center,RiemannianMetric.ricciDissipation] using
            hwr x)
      simpa only [SmoothFunction.lift_apply,A.center,dV] using h
    · intro x
      change φ x ≤ g.scalar x - ((a:ℝ)-a)*w x + (J:ℝ)*((a:ℝ)-a)^2/2
      simpa [RiemannianMetric.smoothScalar] using hin x
  · change g.scalar q - τ*w q + ↑J*τ^2/2 ≤ g.scalar q - τ*w q + ↑J*τ^2
    linarith only [mul_nonneg J.coe_nonneg (sq_nonneg τ)]

/-- Uniform integrated local dissipation on original orbifold rows through
all singularities of the source. -/
theorem CylindricalModel.integral_ricci_dissipation_test_le (S : CylindricalModel g f)
    (he : IsGeometricPresentation e d (SmoothOnLifts A) (fun _ => driftedHeatOperator g f))
    (w : SmoothFunction A) (hs : HasCompactSupport (w : X → ℝ)) (hw : ∀ x, 0 ≤ w x)
    (hwr : ∀ x, w x ≤ g.ricciDissipation x)
    (r : Iio (0 : ℝ)) (q : X) {a b : ℝ} (hab : a ≤ b) (hb : b < r) :
    (∫ s in a..b, pastTestMean e r q w s) ≤ 2 / ((r : ℝ) - b) := by
  let : ConnectedSpace X := S.connected
  obtain ⟨E,heq⟩ := constant_hamilton_energy S.steady
  obtain ⟨J,hJ⟩ := S.scalar_dissipation_step he w hs hwr
  obtain ⟨D,hD⟩ := (hs.isCompact_range w.continuous).exists_bound_of_continuousOn
    (f := id) continuous_id.continuousOn
  have hBR (x : X) : ‖g.scalar x‖ ≤ E := by
    rw [Real.norm_eq_abs,abs_of_nonneg (S.scalar_nonneg x),← heq x]
    exact le_add_of_nonneg_right (metric_inner_self_nonneg (g.lift x) _ _)
  have hh := integral_pastTestMean_le_scalar_drop e r q g.scalar w g.continuous_scalar.measurable
    w.continuous.measurable hBR (fun x => hD _ ⟨x,rfl⟩) J.coe_nonneg
    (he.continuous_integral_backwardProbabilityIn r q w.smooth_lift hs hw w.continuous) hJ hab hb
  have hn : 0 ≤ pastTestMean e r q g.scalar a := by
    rw [pastTestMean,dite_eq_left (hab.trans_lt hb)]
    exact integral_nonneg S.scalar_nonneg
  apply (hh.trans (sub_le_self _ hn)).trans
  rw [pastTestMean,dite_eq_left hb]
  exact S.integral_scalar_backward_le_two_div he r ⟨b,hb⟩ q

end BryantOrbifold
