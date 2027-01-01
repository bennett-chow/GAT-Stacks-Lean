/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OrbifoldHeatSupersolution
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.HeatHeightMean

/-! # The physical second moment of the orbifold potential -/
noncomputable section
open Set Filter MeasureTheory Function Manifold Bamler Topology
open scoped ENNReal Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open BryantBlueprint BryantBlueprint.SphericalEnd
namespace BryantOrbifold
universe u v
variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {A : Atlas X} {g : RiemannianMetric A} {f : SmoothFunction A}
  {G : MetricFlow.{v} (Iio (0 : ℝ))} {e : SliceCoordinates X G} {d : Iio (0 : ℝ) → X → X → ℝ≥0∞}

/-- Every original orbifold heat row has a finite squared potential moment.
The arbitrary real center F retains the exact Hamilton drift. -/
theorem CylindricalModel.integrable_sq_potential_and_integral_le (H : CylindricalModel g f)
    (he : IsGeometricPresentation e d (SmoothOnLifts A) (fun _ => driftedHeatOperator g f))
    {E : ℝ} (hE : ∀ x, g.scalar x + g.energy f x = E)
    (t : Iio (0 : ℝ)) (s : Iio (t : ℝ)) (q : X) (F : ℝ) :
    let τ := (t : ℝ) - s
    let μ := (backwardProbabilityIn e t q s : Measure X)
    Integrable (fun y => (f y-F)^2) μ ∧
      (∫ y, (f y-F)^2 ∂μ) ≤ (f q-F+E*τ)^2 + 2*E*τ := by
  let : ConnectedSpace X := H.connected
  let : CompleteSpace X := H.complete
  let : ProperSpace X := properSpace_of_complete_chain_metric H.length
  let b : Iio (0 : ℝ) := ⟨s,(mem_Iio.mp s.property).trans (mem_Iio.mp t.property)⟩
  have hE0 : 0 ≤ E := by
    rw [← hE q]
    exact add_nonneg (H.scalar_nonneg q) (metric_inner_self_nonneg (g.lift q) _ _)
  let V (r : ℝ) : SmoothFunction A := ⟨fun y => (f y-F+E*(r-b))^2 + 2*E*(r-b),
    fun p => by
      change ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun z => (f.lift p z - F + E*(r-b))^2 + 2*E*(r-b))
      exact ((((f.lift p).contMDiff.sub contMDiff_const).add contMDiff_const).pow 2).add
        contMDiff_const⟩
  let dV := fun (r : ℝ) y => 2*(f y-F+E*(r-b))*E + 2*E
  have hpos (r : ℝ) (hr : (b:ℝ) ≤ r) (y : X) : 0 ≤ V r y :=
    add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.mpr hr))
  apply integrable_le_of_compact_covering_tests (backwardProbabilityIn e t q s)
    (fun y => (f y-F)^2) ((f.continuous.sub continuous_const).pow 2) (fun _ => sq_nonneg _)
    (hpos t s.property.le q)
  intro n
  obtain ⟨ψ,hψ,hψ1,_,hψ01⟩ := A.exists_smooth_cutoff (isCompact_compactCovering X n)
    isOpen_univ (subset_univ _)
  let u : SmoothFunction A := ⟨fun y => ψ y*(f y-F)^2,fun p => by
    change ContMDiff model 𝓘(ℝ, ℝ) ∞ (fun z => ψ.lift p z * (f.lift p z - F)^2)
    exact (ψ.lift p).contMDiff.mul (((f.lift p).contMDiff.sub contMDiff_const).pow 2)⟩
  have hs : HasCompactSupport (u : X → ℝ) := hψ.mul_right
  have hp (y : X) : 0 ≤ u y := mul_nonneg (hψ01 y).1 (sq_nonneg _)
  refine ⟨u,u.continuous,hs,hp,fun y hy => ?_,?_⟩
  · change ψ y * (f y-F)^2 = _
    rw [hψ1 hy]
    exact one_mul _
  rw [integral_backwardProbabilityIn e t q s u.continuous]
  apply H.kernelEvolution_le_supersolution he b t s.property (fun _ h => h.2.trans_lt t.property)
    V dV _ ⟨0,fun r hr => hpos r hr.1⟩ _ _ u hs hp _ t ⟨s.property.le,le_rfl⟩ q
  · change ContinuousOn (fun z : ℝ × X => (f z.2-F+E*(z.1-b))^2+2*E*(z.1-b)) _
    have hf := f.continuous
    fun_prop
  · intro r _ x
    exact (hasDerivAt_squareHeightBarrier_time (f x) F E b r).hasDerivWithinAt
  · intro r _ x
    rw [driftedHeatOperator_eq_weightedLift]
    have hE' (u : (A.chart x).Domain) : hamiltonEnergy (g.lift x) (f.lift x) u = E := by
      simpa only [hamiltonEnergy,g.scalar_project,g.energy_project] using hE ((A.chart x).project u)
    have hR (u : (A.chart x).Domain) : 0 ≤ metricScalarAt (g.lift x) u := by
      rw [← g.scalar_project]
      exact H.scalar_nonneg _
    have h := weighted_squareHeightBarrier_le (g.lift x) (f.lift x) hE' (H.steady x) hR F
      (r-b) (A.chart x).origin
    change weightedLaplacian (g.lift x) (-(f.lift x)) (squareHeightBarrier (f.lift x) F E (r-b))
      (A.chart x).origin ≤ _
    simpa only [SmoothFunction.lift_apply,A.center,dV] using h
  · intro y
    change ψ y*(f y-F)^2 ≤ (f y-F+E*((b:ℝ)-b))^2 + 2*E*((b:ℝ)-b)
    simpa only [sub_self,mul_zero,add_zero] using mul_le_of_le_one_left (sq_nonneg _) (hψ01 y).2

/-- Exact caloric drift and uniform central second moment for the true
stationary probability at every choice of pole and earlier time. -/
theorem CylindricalModel.potential_mean_and_variance (H : CylindricalModel g f)
    (he : IsGeometricPresentation e d (SmoothOnLifts A) (fun _ => driftedHeatOperator g f))
    {E : ℝ} (hE : ∀ x, g.scalar x + g.energy f x = E)
    (t : Iio (0 : ℝ)) (s : Iio (t : ℝ)) (q : X) :
    let τ := (t : ℝ) - s
    let μ := (backwardProbabilityIn e t q s : Measure X)
    let m := f q + E*τ
    Integrable (f : X → ℝ) μ ∧ (∫ y, f y ∂μ) = m ∧
      Integrable (fun y => (f y-m)^2) μ ∧ (∫ y, (f y-m)^2 ∂μ) ≤ 2*E*τ :=
  mean_variance_of_drifting_square_bound _ f f.continuous.aestronglyMeasurable _ _ _
    (H.integrable_sq_potential_and_integral_le he hE t s q)

end BryantOrbifold
