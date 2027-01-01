/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedAncientChartJointRadiusPhase

/-! # The actual joint radius phase in a physical spatial coordinate patch -/
noncomputable section
open Set Filter Function TopologicalSpace MeasureTheory DifferentialGeometry
open Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.MetricFlow.SmoothConvergence
open RicciFlow.Geometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A single physical spatial-distance budget on a coordinate patch produces
an explicit joint coordinate Lipschitz budget for the genuine original radius.
No smoothness or finiteness of that radius is assumed. -/
theorem original_chart_coordinate_radius_phase_lipschitz
    (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (Bamler.SmoothFlow.bamlerHn (Module.finrank ℝ E)))
    (σ : ℕ → ℕ) (mono : StrictMono σ)
    (K : ConvergenceChart (fun o => P.originalOpenPairs (o.map σ))
      (P.originalOpenComparison.reindex (Option.map σ)) ∅)
    (W : Opens K.lim.Carrier) (U : Opens W) (compact : IsCompact (closure (U : Set W)))
    {a b : ℝ} (ab : a ≤ b) (band : Icc a b ⊆ interior K.lim.times)
    {r : ℝ} (rp : 0 < r)
    {V : Type*} [PseudoEMetricSpace V] (S : Set V) (ψ : V → U) (C : ℝ≥0)
    (distance : ∀ t : Icc a b, ∀ x ∈ S, ∀ y ∈ S,
      riemannianEDistOf (((K.lim.metric t).restrictOpen W).restrictOpen U) (ψ x) (ψ y) ≤
        (C : ℝ≥0∞) * edist x y) :
    let α : ℝ≥0 := ⟨4 / (3 * r), by positivity⟩
    let β : ℝ≥0 := ⟨2 * ((Module.finrank ℝ E : ℝ)^2 + 1) / (3 * r^2), by positivity⟩
    LipschitzOnWith (α * C + β)
      (fun q : ℝ × V => characteristicRadiusPhase r
        (P.originalAncientChartRadius σ K q.1 (ψ q.2).val.val)) (Icc a b ×ˢ S) := by
  intro α β
  rintro ⟨s,x⟩ ⟨hs,hx⟩ ⟨t,y⟩ ⟨ht,hy⟩
  have raw := P.original_chart_joint_radius_phase_bound full conc σ mono K W U compact ab band rp
    ⟨s,hs⟩ ⟨t,ht⟩ (ψ x) (ψ y)
  have spatial := distance ⟨s,hs⟩ x hx y hy
  have dx : edist x y ≤ edist (s,x) (t,y) := by
    rw [Prod.edist_eq]
    exact le_max_right _ _
  have dt : edist s t ≤ edist (s,x) (t,y) := by
    rw [Prod.edist_eq]
    exact le_max_left _ _
  have time : ENNReal.ofReal ((2 * ((Module.finrank ℝ E : ℝ)^2 + 1)) /
      (3 * r^2) * |t-s|) = (β : ℝ≥0∞) * edist s t := by
    rw [ENNReal.ofReal_mul (show 0 ≤ 2 * ((Module.finrank ℝ E : ℝ)^2 + 1) /
      (3 * r^2) by positivity), edist_dist, Real.dist_eq, abs_sub_comm]
    change ENNReal.ofReal (β : ℝ) * ENNReal.ofReal |s-t| = _
    rw [ENNReal.ofReal_coe_nnreal]
  have alpha : ENNReal.ofReal (4 / (3 * r)) = (α : ℝ≥0∞) := by
    change ENNReal.ofReal (α : ℝ) = (α : ℝ≥0∞)
    exact ENNReal.ofReal_coe_nnreal
  change edist (characteristicRadiusPhase r (P.originalAncientChartRadius σ K s (ψ x).val.val))
    (characteristicRadiusPhase r (P.originalAncientChartRadius σ K t (ψ y).val.val)) ≤ _
  calc
    _ ≤ (α : ℝ≥0∞) *
        riemannianEDistOf (((K.lim.metric s).restrictOpen W).restrictOpen U) (ψ x) (ψ y) +
        (β : ℝ≥0∞) * edist s t := by
      simpa only [time, alpha] using raw
    _ ≤ (α : ℝ≥0∞) * ((C : ℝ≥0∞) * edist x y) + (β : ℝ≥0∞) * edist s t :=
      add_le_add (mul_le_mul_right spatial _) le_rfl
    _ ≤ (α : ℝ≥0∞) * ((C : ℝ≥0∞) * edist (s,x) (t,y)) +
        (β : ℝ≥0∞) * edist (s,x) (t,y) :=
      add_le_add (mul_le_mul_right (mul_le_mul_right dx _) _) (mul_le_mul_right dt _)
    _ = ((α * C + β : ℝ≥0) : ℝ≥0∞) * edist (s,x) (t,y) := by
      rw [ENNReal.coe_add, ENNReal.coe_mul, add_mul, mul_assoc]
end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
