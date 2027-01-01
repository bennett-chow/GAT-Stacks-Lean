/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.Coverage.FlowHit

/-! Spatial integration of the cost of missed trajectories. -/

noncomputable section

open Bundle Manifold Set Filter MeasureTheory
open scoped ContDiff ENNReal Manifold Topology

namespace DifferentialGeometry

open Analysis.ODE Integral.Measure Geometry.Operator Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The volume of an initial set whose trajectories encounter a zero is at
most its initial weight deficit plus the spatial cost on the region swept out. -/
theorem volume_le_deficit_add_transport_of_hits_zero (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hc : ∀ x : M, ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurve γ X)
    {S D : Set M} (hS : MeasurableSet S) (hD : MeasurableSet D)
    (hflow : ∀ x ∈ S, MapsTo (curveAt X hc x) (Icc 0 1) D)
    {q cost : M → ℝ} (hq : ∀ y ∈ D, MDifferentiableAt I 𝓘(ℝ) q y)
    (hqI : ∀ y ∈ D, q y ∈ Icc 0 1) (hcost : ContinuousOn cost D)
    (hb : ∀ y ∈ D, |mvfderiv I q y (X y)| + |divergence (LeviCivita g) X y| ≤ cost y)
    (hhit : ∀ x ∈ S, ∃ s ∈ Icc (0 : ℝ) 1, q (curveAt X hc x s) = 0) :
    riemannianVolumeMeasure I M g S ≤
      (∫⁻ x in S, ENNReal.ofReal (1 - q x) ∂riemannianVolumeMeasure I M g) +
      ∫⁻ x in D, ENNReal.ofReal (cost x) ∂riemannianVolumeMeasure I M g := by
  classical
  let μ := riemannianVolumeMeasure I M g
  have hsub : S ⊆ D := fun x hx => by
    simpa only [curveAt_zero] using hflow x hx (show (0 : ℝ) ∈ Icc 0 1 by simp)
  let c := D.indicator cost
  have hm : Measurable c := hcost.measurable_piecewise continuousOn_const hD
  have hceq : EqOn c cost D := fun _ hx => indicator_of_mem hx cost
  have hci : ContinuousOn c D := hcost.congr hceq
  have hw : (∫⁻ x in S, ENNReal.ofReal (q x) ∂μ) ≤ ∫⁻ x in D, ENNReal.ofReal (c x) ∂μ := by
    apply le_trans _ (lintegral_flowVolumeJacobian_mul_le g X hc hS
      (fun t ht y hy => by obtain ⟨x, hx, rfl⟩ := hy; exact hflow x hx ⟨ht.1.le, ht.2⟩)
      hm.ennreal_ofReal)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hS] with x hx
    exact weight_le_trajectory_cost_of_hits_zero g X hc x (hflow x hx) hq hqI hci
      (fun y hy => by rw [hceq hy]; exact hb y hy) (hhit x hx)
  have hqm : ContinuousOn q S := fun x hx => (hq x (hsub hx)).continuousAt.continuousWithinAt
  calc
    μ S = ∫⁻ _ in S, (1 : ℝ≥0∞) ∂μ := by simp
    _ = ∫⁻ x in S, ENNReal.ofReal (1 - q x) + ENNReal.ofReal (q x) ∂μ := by
      apply setLIntegral_congr_fun hS
      intro x hx
      dsimp only
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hqI x (hsub hx)).2) (hqI x (hsub hx)).1,
        sub_add_cancel, ENNReal.ofReal_one]
    _ = (∫⁻ x in S, ENNReal.ofReal (1 - q x) ∂μ) + ∫⁻ x in S, ENNReal.ofReal (q x) ∂μ :=
      lintegral_add_right' _ (hqm.aestronglyMeasurable hS).aemeasurable.ennreal_ofReal
    _ ≤ _ := by
      apply add_le_add le_rfl
      exact hw.trans_eq (setLIntegral_congr_fun hD fun x hx => by rw [hceq hx])

end DifferentialGeometry
